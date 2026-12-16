#!/usr/bin/env julia
#=
Independent Zero-Float Verifier 3 (Pure Julia stdlib) for the 2026 Cryptographic
S-Box World-Record Formal Verification Repository.

Run: julia --startup-file=no julia/verify_sboxes.jl

Verifies:
  1. SHA-256 integrity of all 16 flagship JSONs via stdlib SHA.
  2. Strict DAG validity, exact gate counts, AND-depth, and logic depth.
  3. Exhaustive 2^n evaluation and exact algebraic match against FIPS 197 AES,
     GB/T 32907 SM4, exact Dillon (2010), and exact FIDES (CHES 2013).
  4. Exact integer-only cryptographic invariants: bijectivity, involutivity,
     differential uniformity (DDT), nonlinearity (exact integer FWHT), and
     algebraic degree (GF(2) Mobius transform).
=#

using SHA

const REPO_ROOT = dirname(dirname(abspath(@__FILE__)))
const DATA_DIR = joinpath(REPO_ROOT, "data")

const DILLON_2010 = Int[
     0, 54, 48, 13, 15, 18, 53, 35,
    25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37,
    60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62,
    47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,
     9,  6, 23, 32, 30, 12, 55, 22
]

const FIDES_2013 = Int[
    54,  0, 48, 13, 15, 18, 35, 53,
    63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2,
    26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4,
    12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1,
    40, 47, 51, 56,  7, 43, 38, 44
]

const MANIFEST = [
    ("aes_sbox_32and_ad5.json",            8, 108, 32, 73,  3, 0, 5, 28,  4, 112, 7, false, :AES),
    ("aes_sbox_33and_ad4.json",            8, 109, 33, 73,  3, 0, 4, 26,  4, 112, 7, false, :AES),
    ("aes_sbox_42and_ad3.json",            8, 126, 42, 82,  2, 0, 3, 21,  4, 112, 7, false, :AES),
    ("dillon_2010_6bit_11and_ad3.json",    6,  44, 11, 33,  0, 0, 3, 11,  2,  24, 4, false, :DILLON2010),
    ("fides_ches2013_6bit_11and_ad3.json", 6,  45, 11, 32,  2, 0, 3, 14,  2,  24, 4, false, :FIDES2013),
    ("dillon_ea_best_6bit_11and_ad3.json", 6,  41, 11, 30,  0, 0, 3, 11,  2,  24, 4, false, :NONE),
    ("dillon_2010_6bit_ad2.json",          6,  96, 32, 64,  0, 0, 2, 16,  2,  24, 4, false, :DILLON2010),
    ("dillon_ea_6bit_ad2.json",            6,  94, 32, 62,  0, 0, 2, 16,  2,  24, 4, false, :NONE),
    ("sm4_sbox_32and_ad5.json",            8, 113, 32, 68, 12, 1, 5, 23,  4, 112, 7, false, :SM4),
    ("sm4_sbox_33and_ad4.json",            8, 113, 33, 63, 15, 2, 4, 29,  4, 112, 7, false, :SM4),
    ("sm4_sbox_42and_ad3.json",            8, 130, 42, 79,  9, 0, 3, 19,  4, 112, 7, false, :SM4),
    ("s2_tower_inv_AD5_32AND.json",        8,  96, 32, 64,  0, 0, 5, 16,  4, 112, 7, true,  :NONE),
    ("s2_tower_inv_AD4_33AND.json",        8,  98, 33, 65,  0, 0, 4, 14,  4, 112, 7, true,  :NONE),
    ("s2_tower_inv_AD3_42AND.json",        8, 112, 42, 70,  0, 0, 3, 11,  4, 112, 7, true,  :NONE),
    ("s2_md2_16and_chi53.json",            8,  63, 16, 47,  0, 0, 2, 12, 10,  96, 4, false, :NONE),
    ("s2_md3_18and_minv6_involutory.json", 8,  72, 18, 54,  0, 0, 3, 21, 10,  96, 6, true,  :NONE),
]

function gf256_mul(a::Int, b::Int, poly::Int)::Int
    res = 0
    for _ in 1:8
        if (b & 1) != 0
            res ⊻= a
        end
        hi = a & 128
        a = (a << 1) & 255
        if hi != 0
            a ⊻= poly & 255
        end
        b >>= 1
    end
    return res
end

function gf256_inv(x::Int, poly::Int)::Int
    x == 0 && return 0
    res = 1
    base = x
    exp = 254
    while exp > 0
        if (exp & 1) != 0
            res = gf256_mul(res, base, poly)
        end
        base = gf256_mul(base, base, poly)
        exp >>= 1
    end
    @assert gf256_mul(x, res, poly) == 1
    return res
end

rotl8(x::Int, r::Int)::Int = ((x << r) | (x >> (8 - r))) & 255

function build_aes_table()::Vector{Int}
    tbl = Vector{Int}(undef, 256)
    for x in 0:255
        inv = gf256_inv(x, 0x11B |> Int)
        tbl[x + 1] = inv ⊻ rotl8(inv, 1) ⊻ rotl8(inv, 2) ⊻ rotl8(inv, 3) ⊻ rotl8(inv, 4) ⊻ Int(0x63)
    end
    @assert tbl[1] == 0x63 && tbl[256] == 0x16
    return tbl
end

sm4_affine(x::Int)::Int = x ⊻ rotl8(x, 1) ⊻ rotl8(x, 3) ⊻ rotl8(x, 6) ⊻ rotl8(x, 7) ⊻ Int(0xD3)

function build_sm4_table()::Vector{Int}
    tbl = Vector{Int}(undef, 256)
    for x in 0:255
        u = sm4_affine(x)
        v = gf256_inv(u, Int(0x1F5))
        tbl[x + 1] = sm4_affine(v)
    end
    @assert tbl[1] == 0xD6 && tbl[2] == 0x90 && tbl[256] == 0x48
    return tbl
end

function verify_sha256sums()
    sums_path = joinpath(DATA_DIR, "SHA256SUMS.txt")
    expected = Dict{String, String}()
    for line in eachline(sums_path)
        s = strip(line)
        isempty(s) && continue
        parts = split(s)
        expected[parts[2]] = parts[1]
    end
    @assert length(expected) == length(MANIFEST)
    for row in MANIFEST
        fname = row[1]
        actual = bytes2hex(sha256(read(joinpath(DATA_DIR, fname))))
        @assert actual == expected[fname] "SHA-256 mismatch for $fname"
    end
end

function parse_circuit_json(path::String)
    text = read(path, String)
    n_in = parse(Int, match(r"\"n_in\"\s*:\s*(\d+)", text).captures[1])
    n_out = parse(Int, match(r"\"n_out\"\s*:\s*(\d+)", text).captures[1])

    out_m = match(r"\"outputs\"\s*:\s*\[([^\]]*)\]", text)
    outputs = [parse(Int, strip(s)) for s in split(out_m.captures[1], ",") if !isempty(strip(s))]

    gates_m = match(r"\"gates\"\s*:\s*\[(.*)\]\s*\}"s, text)
    gates = Tuple{String, Int, Int}[]
    for gm in eachmatch(r"\[\s*\"(AND|XOR|XNOR|NOT)\"\s*,\s*(\d+)(?:\s*,\s*(\d+))?\s*\]", gates_m.captures[1])
        op = String(gm.captures[1])
        a = parse(Int, gm.captures[2])
        b = gm.captures[3] === nothing ? 0 : parse(Int, gm.captures[3])
        push!(gates, (op, a, b))
    end
    return n_in, n_out, gates, outputs
end

function ddt_uniformity(tbl::Vector{Int}, n::Int)::Int
    N = 1 << n
    max_d = 0
    cnt = zeros(Int, N)
    for dx in 1:(N - 1)
        fill!(cnt, 0)
        for x in 0:(N - 1)
            dy = tbl[x + 1] ⊻ tbl[(x ⊻ dx) + 1]
            c = cnt[dy + 1] + 1
            cnt[dy + 1] = c
            if c > max_d
                max_d = c
            end
        end
    end
    return max_d
end

function nonlinearity_fwht(tbl::Vector{Int}, n::Int)::Int
    N = 1 << n
    max_abs = 0
    w = Vector{Int}(undef, N)
    for b in 1:(N - 1)
        for x in 0:(N - 1)
            w[x + 1] = isodd(count_ones(b & tbl[x + 1])) ? -1 : 1
        end
        step = 1
        while step < N
            i = 1
            while i <= N
                for j in i:(i + step - 1)
                    u = w[j]
                    v = w[j + step]
                    w[j] = u + v
                    w[j + step] = u - v
                end
                i += 2 * step
            end
            step <<= 1
        end
        for val in w
            av = abs(val)
            if av > max_abs
                max_abs = av
            end
        end
    end
    @assert iseven(max_abs)
    return div(N - max_abs, 2)
end

function algebraic_degree(tbl::Vector{Int}, n::Int)::Int
    N = 1 << n
    max_deg = 0
    f = Vector{Int}(undef, N)
    for bit in 0:(n - 1)
        for x in 0:(N - 1)
            f[x + 1] = (tbl[x + 1] >> bit) & 1
        end
        for i in 0:(n - 1)
            step = 1 << i
            j = 1
            while j <= N
                for k in j:(j + step - 1)
                    f[k + step] ⊻= f[k]
                end
                j += 2 * step
            end
        end
        for m in 0:(N - 1)
            if f[m + 1] != 0
                d = count_ones(m)
                if d > max_deg
                    max_deg = d
                end
            end
        end
    end
    return max_deg
end

function main()
    println("=== Verifier 3 (Pure Julia stdlib, zero-float) ===")
    verify_sha256sums()
    println("[PASS] SHA-256 integrity verified for all $(length(MANIFEST)) circuit JSONs.")

    aes_ref = build_aes_table()
    sm4_ref = build_sm4_table()

    for (fname, exp_n, exp_tot, exp_and, exp_xor, exp_xnor, exp_not,
         exp_ad, exp_ld, exp_delta, exp_nl, exp_deg, exp_inv, target) in MANIFEST
        n_in, n_out, gates, outputs = parse_circuit_json(joinpath(DATA_DIR, fname))
        @assert n_in == exp_n && n_out == exp_n
        n_wires = n_in + length(gates)
        ad = zeros(Int, n_wires)
        ld = zeros(Int, n_wires)
        c_and = 0; c_xor = 0; c_xnor = 0; c_not = 0

        for (idx, (op, a, b)) in enumerate(gates)
            w = n_in + idx # 1-based index of wire (n_in + idx - 1)
            w0 = n_in + idx - 1
            @assert 0 <= a < w0
            if op != "NOT"
                @assert 0 <= b < w0
            end
            if op == "AND"
                c_and += 1
                ad[w] = max(ad[a + 1], ad[b + 1]) + 1
                ld[w] = max(ld[a + 1], ld[b + 1]) + 1
            elseif op == "XOR"
                c_xor += 1
                ad[w] = max(ad[a + 1], ad[b + 1])
                ld[w] = max(ld[a + 1], ld[b + 1]) + 1
            elseif op == "XNOR"
                c_xnor += 1
                ad[w] = max(ad[a + 1], ad[b + 1])
                ld[w] = max(ld[a + 1], ld[b + 1]) + 1
            else
                c_not += 1
                ad[w] = ad[a + 1]
                ld[w] = ld[a + 1] + 1
            end
        end

        @assert length(outputs) == n_out
        for o in outputs
            @assert 0 <= o < n_wires
        end
        max_ad = maximum(ad[o + 1] for o in outputs)
        max_ld = maximum(ld[o + 1] for o in outputs)

        @assert length(gates) == exp_tot && c_and == exp_and && c_xor == exp_xor &&
                c_xnor == exp_xnor && c_not == exp_not && max_ad == exp_ad && max_ld == exp_ld

        N = 1 << n_in
        tbl = Vector{Int}(undef, N)
        vals = Vector{Int}(undef, n_wires)
        for x in 0:(N - 1)
            for b in 0:(n_in - 1)
                vals[b + 1] = (x >> b) & 1
            end
            for (idx, (op, a, b)) in enumerate(gates)
                w = n_in + idx
                if op == "AND"
                    vals[w] = vals[a + 1] & vals[b + 1]
                elseif op == "XOR"
                    vals[w] = vals[a + 1] ⊻ vals[b + 1]
                elseif op == "XNOR"
                    vals[w] = 1 ⊻ vals[a + 1] ⊻ vals[b + 1]
                else
                    vals[w] = 1 ⊻ vals[a + 1]
                end
            end
            y = 0
            for (bit, o) in enumerate(outputs)
                if vals[o + 1] != 0
                    y |= (1 << (bit - 1))
                end
            end
            tbl[x + 1] = y
        end

        if target == :AES
            @assert tbl == aes_ref
        elseif target == :SM4
            @assert tbl == sm4_ref
        elseif target == :DILLON2010
            @assert tbl == DILLON_2010
        elseif target == :FIDES2013
            @assert tbl == FIDES_2013
        end

        @assert length(unique(tbl)) == N
        is_inv = all(tbl[tbl[x + 1] + 1] == x for x in 0:(N - 1))
        @assert is_inv == exp_inv

        delta = ddt_uniformity(tbl, n_in)
        nl = nonlinearity_fwht(tbl, n_in)
        deg = algebraic_degree(tbl, n_in)
        @assert delta == exp_delta && nl == exp_nl && deg == exp_deg

        println(rpad(fname, 37), lpad(string(n_in), 2), "  tot=", lpad(string(exp_tot), 3),
                "  AND=", lpad(string(exp_and), 2), "  AD=", exp_ad, "  LD=", lpad(string(exp_ld), 2),
                "  delta=", lpad(string(delta), 2), "  NL=", lpad(string(nl), 3),
                "  deg=", deg, "  inv=", is_inv ? "YES" : "no")
    end

    println("[PASS] All $(length(MANIFEST)) circuits independently verified in pure Julia stdlib (zero floats).")
    flush(stdout)
end

main()

import SboxAES108.CryptoProps

/-!
# Certified 11-AND Exact Dillon (2010) & Open Butterfly EA-Class 6-Bit APN Circuits (`AD = 3`)
-/

namespace SboxAES108

def dillon2010_11Circuit : Circuit where
  nIn := 6
  nOut := 6
  gates := [
    ⟨.xor, 0, 1⟩,
    ⟨.xor, 2, 6⟩,
    ⟨.and, 0, 1⟩,
    ⟨.and, 0, 7⟩,
    ⟨.and, 1, 7⟩,
    ⟨.xor, 5, 8⟩,
    ⟨.xor, 1, 11⟩,
    ⟨.xor, 9, 12⟩,
    ⟨.xor, 2, 4⟩,
    ⟨.xor, 10, 14⟩,
    ⟨.xor, 3, 11⟩,
    ⟨.xor, 7, 16⟩,
    ⟨.and, 15, 13⟩,
    ⟨.and, 15, 17⟩,
    ⟨.and, 13, 17⟩,
    ⟨.xor, 3, 9⟩,
    ⟨.xor, 19, 21⟩,
    ⟨.xor, 2, 22⟩,
    ⟨.xor, 7, 22⟩,
    ⟨.xor, 1, 22⟩,
    ⟨.xor, 15, 21⟩,
    ⟨.xor, 20, 26⟩,
    ⟨.xor, 0, 27⟩,
    ⟨.xor, 16, 18⟩,
    ⟨.xor, 22, 29⟩,
    ⟨.xor, 0, 30⟩,
    ⟨.xor, 1, 27⟩,
    ⟨.and, 32, 25⟩,
    ⟨.and, 24, 31⟩,
    ⟨.and, 28, 30⟩,
    ⟨.and, 7, 30⟩,
    ⟨.and, 27, 23⟩,
    ⟨.xor, 30, 32⟩,
    ⟨.xor, 32, 33⟩,
    ⟨.xor, 34, 39⟩,
    ⟨.xor, 7, 40⟩,
    ⟨.xor, 36, 38⟩,
    ⟨.xor, 37, 42⟩,
    ⟨.xor, 29, 43⟩,
    ⟨.xor, 2, 29⟩,
    ⟨.xor, 40, 45⟩,
    ⟨.xor, 8, 35⟩,
    ⟨.xor, 34, 47⟩,
    ⟨.xor, 43, 48⟩
  ]
  outputs := [44, 41, 30, 46, 38, 49]

private def dillon2010_11AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1],
  #[1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2],
  #[2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 3],
  #[3, 3]
]

private def dillon2010_11LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 2, 1, 3, 3, 2, 3, 4, 1, 4],
  #[3, 4, 5, 5, 5, 4, 6, 7, 7, 7, 5, 6, 7, 6, 7, 8],
  #[7, 8, 9, 8, 8, 8, 8, 9, 10, 11, 9, 10, 11, 7, 11, 9],
  #[10, 11]
]

theorem dillon2010_11_metrics :
    dillon2010_11Circuit.wf = true ∧
    dillon2010_11Circuit.totalGates = 44 ∧
    dillon2010_11Circuit.countAnd = 11 ∧
    dillon2010_11Circuit.countXor = 33 ∧
    dillon2010_11Circuit.countXnor = 0 ∧
    dillon2010_11Circuit.countNot = 0 ∧
    dillon2010_11Circuit.andDepth = 3 ∧
    dillon2010_11Circuit.logicDepth = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace dillon2010_11Circuit dillon2010_11AdTrace 3 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace dillon2010_11Circuit dillon2010_11LdTrace 11 rfl rfl rfl rfl⟩

private def dillon2010_11WireTrace : Array (Array (BitVec 64)) := #[
  #[0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64, 0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64, 0x6666666666666666#64, 0x9696969696969696#64, 0x8888888888888888#64, 0x8282828282828282#64, 0x8484848484848484#64, 0x7777777788888888#64, 0xbbbbbbbb44444444#64, 0x39393939c6c6c6c6#64, 0xf0ff0f00f0ff0f0#64, 0x8b8b74748b8b7474#64],
  #[0x8877887777887788#64, 0x1ee11ee1e11ee11e#64, 0x909303082824444#64, 0xa811460810a6014#64, 0x18211821c006c006#64, 0x7d827d827d827d82#64, 0x770369e2fc881d96#64, 0x87f399120c78ed66#64, 0xe195ff746a1e8b00#64, 0xbbcfa52e3044d15a#64, 0xf60909f6f60909f6#64, 0xee2811d7360fc9f0#64, 0x4482bb7d9ca5635a#64, 0x817eb847f50a33cc#64, 0xf67dd1a509822e5a#64, 0x5cd77b0fa32884f0#64],
  #[0x22e4dd1bfac3053c#64, 0x22c4850a30400118#64, 0x40957b0422088000#64, 0x440091250880225a#64, 0x9614908400820612#64, 0x862011120408c960#64, 0xd4990cbef3412b66#64, 0x205811ca830424#64, 0x40b52315e88b8424#64, 0xd623b5837e1d12b2#64, 0x428d9c3af3c32d74#64, 0xc4ad8d28f7cbe414#64, 0x45d3356f02c1d7d8#64, 0x718e48b705fac33c#64, 0x313b6ba2ed714718#64, 0xcc8819ad8008aad2#64],
  #[0x8c1d62a9a2002ad2#64, 0x48b0ef8155cbcec6#64]
]

theorem dillon2010_11_correct : ∀ x : BitVec 6, dillon2010_11Circuit.evalBitVec 6 x = dillon2010Table x :=
  Circuit.evalBitVec_eq_of_sliceTrace dillon2010_11Circuit 6 dillon2010Table dillon2010_11WireTrace dillon2010Slices
    rfl rfl rfl rfl rfl rfl

theorem dillon2010_11_crypto :
    Bijective (dillon2010_11Circuit.evalBitVec 6) ∧
    DiffUniform (dillon2010_11Circuit.evalBitVec 6) 2 ∧
    Nonlinearity (dillon2010_11Circuit.evalBitVec 6) 24 ∧
    AlgDegree (dillon2010_11Circuit.evalBitVec 6) 4 :=
  ⟨bijective_congr (fun x => (dillon2010_11_correct x).symm) dillon2010_bijective,
   diffUniform_congr (fun x => (dillon2010_11_correct x).symm) dillon2010_diffUniform_2,
   nonlinearity_congr (fun x => (dillon2010_11_correct x).symm) dillon2010_nonlinearity_24,
   algDegree_congr (fun x => (dillon2010_11_correct x).symm) dillon2010_algDegree_4⟩

def dillonEa11Circuit : Circuit where
  nIn := 6
  nOut := 6
  gates := [
    ⟨.and, 0, 1⟩,
    ⟨.and, 0, 2⟩,
    ⟨.and, 1, 2⟩,
    ⟨.xor, 2, 5⟩,
    ⟨.xor, 6, 9⟩,
    ⟨.xor, 1, 4⟩,
    ⟨.xor, 7, 11⟩,
    ⟨.xor, 6, 12⟩,
    ⟨.xor, 0, 3⟩,
    ⟨.xor, 1, 2⟩,
    ⟨.xor, 8, 15⟩,
    ⟨.xor, 14, 16⟩,
    ⟨.and, 17, 13⟩,
    ⟨.and, 17, 10⟩,
    ⟨.and, 13, 10⟩,
    ⟨.xor, 5, 12⟩,
    ⟨.xor, 19, 21⟩,
    ⟨.xor, 15, 22⟩,
    ⟨.xor, 0, 22⟩,
    ⟨.xor, 17, 21⟩,
    ⟨.xor, 20, 25⟩,
    ⟨.xor, 1, 26⟩,
    ⟨.xor, 10, 18⟩,
    ⟨.xor, 23, 28⟩,
    ⟨.xor, 0, 29⟩,
    ⟨.xor, 26, 29⟩,
    ⟨.xor, 0, 27⟩,
    ⟨.and, 26, 22⟩,
    ⟨.and, 23, 30⟩,
    ⟨.and, 32, 29⟩,
    ⟨.and, 2, 31⟩,
    ⟨.and, 27, 24⟩,
    ⟨.xor, 24, 33⟩,
    ⟨.xor, 35, 38⟩,
    ⟨.xor, 32, 34⟩,
    ⟨.xor, 38, 40⟩,
    ⟨.xor, 2, 6⟩,
    ⟨.xor, 39, 42⟩,
    ⟨.xor, 16, 37⟩,
    ⟨.xor, 30, 44⟩,
    ⟨.xor, 36, 45⟩
  ]
  outputs := [46, 41, 43, 26, 24, 29]

private def dillonEa11AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0],
  #[1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2],
  #[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3]
]

private def dillonEa11LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 2, 3, 1, 1],
  #[2, 3, 4, 4, 4, 3, 5, 6, 6, 4, 5, 6, 5, 7, 8, 8],
  #[7, 6, 9, 8, 9, 7, 7, 9, 10, 11, 2, 10, 8, 9, 10]
]

theorem dillonEa11_metrics :
    dillonEa11Circuit.wf = true ∧
    dillonEa11Circuit.totalGates = 41 ∧
    dillonEa11Circuit.countAnd = 11 ∧
    dillonEa11Circuit.countXor = 30 ∧
    dillonEa11Circuit.countXnor = 0 ∧
    dillonEa11Circuit.countNot = 0 ∧
    dillonEa11Circuit.andDepth = 3 ∧
    dillonEa11Circuit.logicDepth = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace dillonEa11Circuit dillonEa11AdTrace 3 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace dillonEa11Circuit dillonEa11LdTrace 11 rfl rfl rfl rfl⟩

private def dillonEa11WireTrace : Array (Array (BitVec 64)) := #[
  #[0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64, 0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64, 0x8888888888888888#64, 0xa0a0a0a0a0a0a0a0#64, 0xc0c0c0c0c0c0c0c0#64, 0xf0f0f0ff0f0f0f0#64, 0x8787878778787878#64, 0x3333cccc3333cccc#64, 0x93936c6c93936c6c#64, 0x1b1be4e41b1be4e4#64, 0x55aa55aa55aa55aa#64, 0x3c3c3c3c3c3c3c3c#64],
  #[0xfcfcfcfcfcfcfcfc#64, 0xa956a956a956a956#64, 0x912a0440912a044#64, 0x8106810628502850#64, 0x303848418186060#64, 0x6c6c939393936c6c#64, 0xed6a1295bbc3443c#64, 0xd1562ea987ff7800#64, 0x47c0b83f1169ee96#64, 0xc53a3ac53ac5c53a#64, 0xc639be4122dda55a#64, 0xaf5728dee116996#64, 0x8e9527c3716ad83c#64, 0x5fc3096af695a03c#64, 0xf569a3c05c3f0a96#64, 0x99fab72bd4480566#64],
  #[0xa05fd82744bbc33c#64, 0xc428120122c10418#64, 0xd1402280043f0800#64, 0x4308224491803c#64, 0x90f0b020d0400060#64, 0x2c0300d00016896#64, 0x83e8aa3e33a8ea8e#64, 0x83aba21c77396ab2#64, 0x711ffaa74084cb3c#64, 0xf2f75099732c21b2#64, 0x7878787878787878#64, 0xfbd3da640f4112ca#64, 0xfe3cccf1fcfd946a#64, 0xb556f31a0c29efc#64, 0x9ba5df1170829e9c#64]
]

private def dillonEa11Table : Array (BitVec 6) := #[0#6, 30#6, 49#6, 45#6, 59#6, 34#6, 12#6, 23#6, 10#6, 21#6, 25#6, 17#6, 5#6, 58#6, 16#6, 57#6, 60#6, 1#6, 42#6, 26#6, 40#6, 18#6, 28#6, 41#6, 22#6, 46#6, 36#6, 4#6, 51#6, 43#6, 35#6, 32#6, 27#6, 48#6, 20#6, 50#6, 19#6, 52#6, 44#6, 2#6, 33#6, 13#6, 9#6, 61#6, 31#6, 24#6, 7#6, 29#6, 47#6, 38#6, 3#6, 8#6, 14#6, 11#6, 54#6, 55#6, 53#6, 63#6, 56#6, 37#6, 39#6, 6#6, 62#6, 15#6]
private def dillonEa11InvTable : Array (BitVec 6) := #[0#6, 17#6, 39#6, 50#6, 27#6, 12#6, 61#6, 46#6, 51#6, 42#6, 8#6, 53#6, 6#6, 41#6, 52#6, 63#6, 14#6, 11#6, 21#6, 36#6, 34#6, 9#6, 24#6, 7#6, 45#6, 10#6, 19#6, 32#6, 22#6, 47#6, 1#6, 44#6, 31#6, 40#6, 5#6, 30#6, 26#6, 59#6, 49#6, 60#6, 20#6, 23#6, 18#6, 29#6, 38#6, 3#6, 25#6, 48#6, 33#6, 2#6, 35#6, 28#6, 37#6, 56#6, 54#6, 55#6, 58#6, 15#6, 13#6, 4#6, 16#6, 43#6, 62#6, 57#6]
private def dillonEa11Fn (x : BitVec 6) : BitVec 6 := dillonEa11Table.getD x.toNat 0#6
private def dillonEa11InvFn (x : BitVec 6) : BitVec 6 := dillonEa11InvTable.getD x.toNat 0#6
private def dillonEa11SlicesLit : List (BitVec 64) := [0x9ba5df1170829e9c#64, 0xf2f75099732c21b2#64, 0xfbd3da640f4112ca#64, 0xc639be4122dda55a#64, 0x47c0b83f1169ee96#64, 0x5fc3096af695a03c#64]
private def dillonEa11Packed : Nat := 0xf3e062725383f3537360b0e0803262f1d07181f3d090d21022c34133214301b20232b3304242e16291c12281a2a013c39103a051119150a170c223b2d311e00

private theorem dillonEa11_slices_eq : dillonEa11SlicesLit = Circuit.funcToSlices 6 dillonEa11Fn := rfl

private theorem dillonEa11_eval_eq : ∀ x : BitVec 6, dillonEa11Circuit.evalBitVec 6 x = dillonEa11Fn x :=
  Circuit.evalBitVec_eq_of_sliceTrace dillonEa11Circuit 6 dillonEa11Fn dillonEa11WireTrace dillonEa11SlicesLit
    rfl rfl rfl rfl rfl dillonEa11_slices_eq

theorem dillonEa11_crypto :
    Bijective (dillonEa11Circuit.evalBitVec 6) ∧
    DiffUniform (dillonEa11Circuit.evalBitVec 6) 2 ∧
    Nonlinearity (dillonEa11Circuit.evalBitVec 6) 24 ∧
    AlgDegree (dillonEa11Circuit.evalBitVec 6) 4 := by
  have hbij : Bijective dillonEa11Fn :=
    bijective_of_inv dillonEa11Fn dillonEa11InvFn
      (fun x => beq_iff_eq.mp (allBV_sound 6 (fun v => dillonEa11InvFn (dillonEa11Fn v) == v) rfl x))
      (fun y => beq_iff_eq.mp (allBV_sound 6 (fun v => dillonEa11Fn (dillonEa11InvFn v) == v) rfl y))
  have hddt : DiffUniform dillonEa11Fn 2 :=
    diffUniform_of_ddtPack6 dillonEa11Fn dillonEa11Packed 2 (by decide) rfl rfl 1#6 30#6 (by decide) rfl
  have hnl : Nonlinearity dillonEa11Fn 24 :=
    nonlinearity_of_walsh6 dillonEa11Fn dillonEa11SlicesLit dillonEa11_slices_eq 24 (by decide) rfl 3#6 1#6 (by decide) rfl
  have hdeg : AlgDegree dillonEa11Fn 4 :=
    algDegree_of_mobius 6 dillonEa11Fn dillonEa11SlicesLit dillonEa11_slices_eq 4 rfl 0 (by decide) 15#6 rfl rfl
  exact ⟨bijective_congr (fun x => (dillonEa11_eval_eq x).symm) hbij,
         diffUniform_congr (fun x => (dillonEa11_eval_eq x).symm) hddt,
         nonlinearity_congr (fun x => (dillonEa11_eval_eq x).symm) hnl,
         algDegree_congr (fun x => (dillonEa11_eval_eq x).symm) hdeg⟩

end SboxAES108

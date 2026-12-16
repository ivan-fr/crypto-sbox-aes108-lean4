import SboxAES108.CryptoProps

/-!
# Certified 11-AND Exact FIDES (Bilgin et al., CHES 2013) 6-Bit APN Circuit (`AD = 3`)

Computes the exact published FIDES 6-bit APN S-box (`fides2013Table`, Bilgin et al., CHES 2013)
in **11 AND + 32 XOR + 2 XNOR + 0 NOT = 45 total gates**, `AD = 3`, `LD = 14`,
improving upon SLICE (*TCHES 2026*, `12 AND / 51 gates`) by −1 AND and −6 total gates.
-/

namespace SboxAES108

def fidesChes2013_11Circuit : Circuit where
  nIn := 6
  nOut := 6
  gates := [
    ⟨.xnor, 0, 2⟩,
    ⟨.xor, 6, 1⟩,
    ⟨.xor, 4, 5⟩,
    ⟨.xnor, 0, 8⟩,
    ⟨.and, 7, 1⟩,
    ⟨.and, 7, 9⟩,
    ⟨.and, 1, 9⟩,
    ⟨.xor, 5, 10⟩,
    ⟨.xor, 1, 13⟩,
    ⟨.xor, 11, 14⟩,
    ⟨.xor, 12, 2⟩,
    ⟨.xor, 3, 13⟩,
    ⟨.xor, 9, 17⟩,
    ⟨.and, 16, 15⟩,
    ⟨.and, 16, 18⟩,
    ⟨.and, 15, 18⟩,
    ⟨.xor, 3, 11⟩,
    ⟨.xor, 20, 22⟩,
    ⟨.xor, 9, 23⟩,
    ⟨.xor, 6, 24⟩,
    ⟨.xor, 1, 23⟩,
    ⟨.xor, 16, 22⟩,
    ⟨.xor, 21, 27⟩,
    ⟨.xor, 7, 28⟩,
    ⟨.xor, 17, 19⟩,
    ⟨.xor, 23, 30⟩,
    ⟨.xor, 7, 31⟩,
    ⟨.xor, 1, 28⟩,
    ⟨.and, 33, 26⟩,
    ⟨.and, 24, 32⟩,
    ⟨.and, 29, 31⟩,
    ⟨.and, 9, 31⟩,
    ⟨.and, 28, 25⟩,
    ⟨.xor, 31, 33⟩,
    ⟨.xor, 33, 34⟩,
    ⟨.xor, 35, 40⟩,
    ⟨.xor, 9, 41⟩,
    ⟨.xor, 37, 39⟩,
    ⟨.xor, 38, 43⟩,
    ⟨.xor, 30, 44⟩,
    ⟨.xor, 6, 30⟩,
    ⟨.xor, 42, 46⟩,
    ⟨.xor, 10, 36⟩,
    ⟨.xor, 35, 48⟩,
    ⟨.xor, 44, 49⟩
  ]
  outputs := [45, 42, 31, 47, 39, 50]

private def fidesChes2013_11AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2],
  #[2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3],
  #[3, 3, 3]
]

private def fidesChes2013_11LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 3, 3, 3, 4, 5, 6],
  #[4, 5, 6, 7, 7, 7, 4, 8, 9, 10, 9, 5, 8, 9, 8, 9],
  #[10, 9, 10, 11, 10, 10, 11, 10, 11, 12, 13, 11, 12, 13, 9, 14],
  #[11, 12, 13]
]

theorem fidesChes2013_11_metrics :
    fidesChes2013_11Circuit.wf = true ∧
    fidesChes2013_11Circuit.totalGates = 45 ∧
    fidesChes2013_11Circuit.countAnd = 11 ∧
    fidesChes2013_11Circuit.countXor = 32 ∧
    fidesChes2013_11Circuit.countXnor = 2 ∧
    fidesChes2013_11Circuit.countNot = 0 ∧
    fidesChes2013_11Circuit.andDepth = 3 ∧
    fidesChes2013_11Circuit.logicDepth = 14 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace fidesChes2013_11Circuit fidesChes2013_11AdTrace 3 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace fidesChes2013_11Circuit fidesChes2013_11LdTrace 14 rfl rfl rfl rfl⟩

private def fidesChes2013_11WireTrace : Array (Array (BitVec 64)) := #[
  #[0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64, 0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64, 0xa5a5a5a5a5a5a5a5#64, 0x6969696969696969#64, 0xffffffff0000#64, 0x5555aaaaaaaa5555#64, 0x4848484848484848#64, 0x4141282828284141#64, 0x4444888888884444#64, 0xb7b7b7b748484848#64, 0x7b7b7b7b84848484#64, 0x3a3a5353acacc5c5#64],
  #[0xb4b478787878b4b4#64, 0x48b748b7b748b748#64, 0x1de2e21d1de2e21d#64, 0x3030505028288484#64, 0x14a060181860a014#64, 0x182242110ca0c005#64, 0xbe41d728d728be41#64, 0xaae1b730cf481e55#64, 0xffb41d9a65e24b00#64, 0x5a11b83fc047eea5#64, 0x662d7bfc0384d299#64, 0xaf5af50af500af5#64, 0x12d7ed41a3f0caf0#64, 0x7bbe8428ca99a399#64, 0x788718e79f6033cc#64, 0xd266afd750282d99#64],
  #[0xbb0fc6be394144f0#64, 0xde1b218d6f3c063c#64, 0x4609218c03040218#64, 0xbb04049a21404000#64, 0x5226840040082199#64, 0x5044aa8200280511#64, 0x1211a8018040caa0#64, 0xc7d8e5a3f142ba5#64, 0x981200016c380424#64, 0x2316049b4d784424#64, 0x7643ae31e7d21171#64, 0x5c3924d83f3c2eb4#64, 0x4e288cd9bf7ce414#64, 0x36af943e201cd7d8#64, 0xdd22bd423ac59669#64, 0xab611373dd178718#64],
  #[0x1a6ecc48084069d1#64, 0xa16ac8d2290029d1#64, 0xef42440b967ccdc5#64]
]

theorem fidesChes2013_11_correct :
    ∀ x : BitVec 6, fidesChes2013_11Circuit.evalBitVec 6 x = fides2013Table x :=
  Circuit.evalBitVec_eq_of_sliceTrace fidesChes2013_11Circuit 6 fides2013Table
    fidesChes2013_11WireTrace fides2013Slices rfl rfl rfl rfl rfl rfl

theorem fidesChes2013_11_crypto :
    Bijective (fidesChes2013_11Circuit.evalBitVec 6) ∧
    DiffUniform (fidesChes2013_11Circuit.evalBitVec 6) 2 ∧
    Nonlinearity (fidesChes2013_11Circuit.evalBitVec 6) 24 ∧
    AlgDegree (fidesChes2013_11Circuit.evalBitVec 6) 4 :=
  ⟨bijective_congr (fun x => (fidesChes2013_11_correct x).symm) fides2013_bijective,
   diffUniform_congr (fun x => (fidesChes2013_11_correct x).symm) fides2013_diffUniform_2,
   nonlinearity_congr (fun x => (fidesChes2013_11_correct x).symm) fides2013_nonlinearity_24,
   algDegree_congr (fun x => (fidesChes2013_11_correct x).symm) fides2013_algDegree_4⟩

end SboxAES108

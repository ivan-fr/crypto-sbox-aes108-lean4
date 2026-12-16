import SboxAES108.CryptoProps

/-!
# Certified Optimal AND-Depth 2 Dillon / FIDES 6-Bit APN Circuits (`AD = 2`)
-/

namespace SboxAES108

def dillonFidesAd2Circuit : Circuit where
  nIn := 6
  nOut := 6
  gates := [
    ⟨.and, 0, 1⟩,
    ⟨.and, 0, 2⟩,
    ⟨.and, 0, 3⟩,
    ⟨.and, 0, 4⟩,
    ⟨.and, 0, 5⟩,
    ⟨.and, 1, 2⟩,
    ⟨.and, 1, 3⟩,
    ⟨.and, 1, 4⟩,
    ⟨.and, 1, 5⟩,
    ⟨.and, 2, 3⟩,
    ⟨.and, 2, 4⟩,
    ⟨.and, 2, 5⟩,
    ⟨.and, 3, 4⟩,
    ⟨.and, 3, 5⟩,
    ⟨.and, 4, 5⟩,
    ⟨.xor, 3, 5⟩,
    ⟨.xor, 0, 3⟩,
    ⟨.xor, 3, 4⟩,
    ⟨.xor, 0, 2⟩,
    ⟨.xor, 5, 6⟩,
    ⟨.xor, 0, 7⟩,
    ⟨.xor, 1, 21⟩,
    ⟨.xor, 2, 3⟩,
    ⟨.xor, 7, 28⟩,
    ⟨.and, 16, 22⟩,
    ⟨.and, 16, 25⟩,
    ⟨.and, 16, 21⟩,
    ⟨.and, 16, 0⟩,
    ⟨.and, 14, 23⟩,
    ⟨.and, 14, 24⟩,
    ⟨.and, 14, 29⟩,
    ⟨.and, 14, 0⟩,
    ⟨.and, 12, 26⟩,
    ⟨.and, 12, 4⟩,
    ⟨.and, 12, 24⟩,
    ⟨.and, 19, 0⟩,
    ⟨.and, 19, 24⟩,
    ⟨.and, 7, 21⟩,
    ⟨.and, 9, 27⟩,
    ⟨.and, 9, 5⟩,
    ⟨.and, 9, 1⟩,
    ⟨.xor, 16, 18⟩,
    ⟨.xor, 26, 47⟩,
    ⟨.xor, 29, 48⟩,
    ⟨.xor, 33, 49⟩,
    ⟨.xor, 15, 50⟩,
    ⟨.xor, 40, 51⟩,
    ⟨.xor, 46, 52⟩,
    ⟨.xor, 1, 53⟩,
    ⟨.xor, 4, 48⟩,
    ⟨.xor, 39, 55⟩,
    ⟨.xor, 32, 56⟩,
    ⟨.xor, 2, 57⟩,
    ⟨.xor, 42, 58⟩,
    ⟨.xor, 43, 59⟩,
    ⟨.xor, 10, 60⟩,
    ⟨.xor, 11, 61⟩,
    ⟨.xor, 36, 62⟩,
    ⟨.xor, 6, 63⟩,
    ⟨.xor, 12, 53⟩,
    ⟨.xor, 21, 65⟩,
    ⟨.xor, 37, 54⟩,
    ⟨.xor, 33, 64⟩,
    ⟨.xor, 20, 35⟩,
    ⟨.xor, 5, 69⟩,
    ⟨.xor, 14, 68⟩,
    ⟨.xor, 70, 71⟩,
    ⟨.xor, 9, 64⟩,
    ⟨.xor, 13, 22⟩,
    ⟨.xor, 17, 73⟩,
    ⟨.xor, 74, 75⟩,
    ⟨.xor, 2, 67⟩,
    ⟨.xor, 17, 77⟩,
    ⟨.xor, 19, 43⟩,
    ⟨.xor, 4, 79⟩,
    ⟨.xor, 78, 80⟩,
    ⟨.xor, 8, 81⟩,
    ⟨.xor, 56, 70⟩,
    ⟨.xor, 45, 83⟩,
    ⟨.xor, 31, 84⟩,
    ⟨.xor, 41, 85⟩,
    ⟨.xor, 9, 86⟩,
    ⟨.xor, 18, 87⟩,
    ⟨.xor, 50, 87⟩,
    ⟨.xor, 6, 89⟩,
    ⟨.xor, 19, 49⟩,
    ⟨.xor, 13, 91⟩,
    ⟨.xor, 51, 90⟩,
    ⟨.xor, 92, 93⟩,
    ⟨.xor, 38, 88⟩,
    ⟨.xor, 34, 95⟩,
    ⟨.xor, 44, 96⟩,
    ⟨.xor, 17, 20⟩,
    ⟨.xor, 1, 30⟩,
    ⟨.xor, 97, 98⟩,
    ⟨.xor, 99, 100⟩
  ]
  outputs := [94, 72, 66, 76, 82, 101]

private def dillonFidesAd2AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1],
  #[1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2],
  #[2, 2, 1, 2, 2, 2]
]

private def dillonFidesAd2LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 3],
  #[2, 2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 2, 3, 2, 2, 2],
  #[3, 4, 5, 6, 7, 8, 9, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  #[13, 9, 10, 10, 14, 3, 4, 15, 16, 14, 2, 15, 16, 11, 12, 3],
  #[4, 13, 14, 6, 7, 8, 9, 10, 11, 11, 12, 5, 6, 13, 14, 12],
  #[13, 14, 2, 3, 15, 16]
]

theorem dillonFidesAd2_metrics :
    dillonFidesAd2Circuit.wf = true ∧
    dillonFidesAd2Circuit.totalGates = 96 ∧
    dillonFidesAd2Circuit.countAnd = 32 ∧
    dillonFidesAd2Circuit.countXor = 64 ∧
    dillonFidesAd2Circuit.countXnor = 0 ∧
    dillonFidesAd2Circuit.countNot = 0 ∧
    dillonFidesAd2Circuit.andDepth = 2 ∧
    dillonFidesAd2Circuit.logicDepth = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace dillonFidesAd2Circuit dillonFidesAd2AdTrace 2 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace dillonFidesAd2Circuit dillonFidesAd2LdTrace 16 rfl rfl rfl rfl⟩

private def dillonFidesAd2WireTrace : Array (Array (BitVec 64)) := #[
  #[0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64, 0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64, 0x8888888888888888#64, 0xa0a0a0a0a0a0a0a0#64, 0xaa00aa00aa00aa00#64, 0xaaaa0000aaaa0000#64, 0xaaaaaaaa00000000#64, 0xc0c0c0c0c0c0c0c0#64, 0xcc00cc00cc00cc00#64, 0xcccc0000cccc0000#64, 0xcccccccc00000000#64, 0xf000f000f000f000#64],
  #[0xf0f00000f0f00000#64, 0xf0f0f0f000000000#64, 0xff000000ff000000#64, 0xff00ff0000000000#64, 0xffff000000000000#64, 0xff00ffff00ff00#64, 0x55aa55aa55aa55aa#64, 0xffff0000ffff00#64, 0x5a5a5a5a5a5a5a5a#64, 0x7777777788888888#64, 0xa0a0a0a0a0a0a0a#64, 0xcc33cc3333cc33cc#64, 0xff00ff00ff00ff0#64, 0xaf50af50af50af50#64, 0x50a0000050a00000#64, 0x7070000080800000#64],
  #[0xf00000f0000000#64, 0xa0a00000a0a00000#64, 0xcccc0000000000#64, 0x4848484800000000#64, 0x8c408c4000000000#64, 0x8888888800000000#64, 0x800080008000800#64, 0xcc000000cc000000#64, 0x4800480048004800#64, 0xaa00aa0000000000#64, 0x5a005a0000000000#64, 0xa000a0a000a000#64, 0x8822000022880000#64, 0xaaaa000000000000#64, 0x8888000088880000#64, 0xff000000ff00000#64],
  #[0x5fa0a0a05fa0a0a#64, 0xaaaaa55aaaaaa55a#64, 0xa0aa55a0a0aa55a#64, 0xfa0a555afa0a555a#64, 0xb20a1d5ab20a1d5a#64, 0x3a821d5a3a821d5a#64, 0xf64ed196f64ed196#64, 0xfa050a0afa050a0a#64, 0x36050a0a36050a0a#64, 0x36f50a0ac6050a0a#64, 0xc605fafa36f5fafa#64, 0x9c05a0fa36f5fafa#64, 0x9ca5a05a96f55afa#64, 0x360f0af096f55afa#64, 0xf6cfca3056359a3a#64, 0x7a8f467056359a3a#64],
  #[0xf207cef8debd12b2#64, 0xf682d15af682d15a#64, 0xf67dd1a509822e5a#64, 0x7ec6591ef64ed196#64, 0x52a7cef87e1d12b2#64, 0xb7b7484800000000#64, 0x4848b7b700000000#64, 0x9e6b02347e1d12b2#64, 0xd623b5837e1d12b2#64, 0x58adcef8741712b2#64, 0x996655aa996655aa#64, 0xa85d3e08741712b2#64, 0x313b6ba2ed714718#64, 0x8e36a9ee06be2166#64, 0x7ec6591e06be2166#64, 0xffa0ffa0a000a000#64],
  #[0x5fffa05fffa000#64, 0x7e99a6be59418166#64, 0xd4990cbef3412b66#64, 0x7e4dbdbd36050a0a#64, 0xd4e7bdbd36050a0a#64, 0xa497bdbdb6850a0a#64, 0xe9717bdb6850a0a#64, 0xa43d17bd1c2f0a0a#64, 0x5b3d17bde32f0a0a#64, 0xae37b2e71625af50#64, 0x26bf3a6f9ead27d8#64, 0x55aa5a5aaaaaa55a#64, 0x99665a5a6666a55a#64, 0xdcb56f3564a77282#64, 0x45d3356f02c1d7d8#64, 0x533d1fbdeb2f020a#64],
  #[0x53f1d3bdeb2f020a#64, 0xdbd3d3bdc9a7020a#64, 0xf0ff0f000000000#64, 0x9c6ccccc9c6ccccc#64, 0xd4dc234dc9a7020a#64, 0x48b0ef8155cbcec6#64]
]

theorem dillonFidesAd2_correct : ∀ x : BitVec 6, dillonFidesAd2Circuit.evalBitVec 6 x = fidesDillon x :=
  Circuit.evalBitVec_eq_of_sliceTrace dillonFidesAd2Circuit 6 fidesDillon dillonFidesAd2WireTrace fidesDillonSlices
    rfl rfl rfl rfl rfl rfl

theorem dillonFidesAd2_crypto :
    Bijective (dillonFidesAd2Circuit.evalBitVec 6) ∧
    DiffUniform (dillonFidesAd2Circuit.evalBitVec 6) 2 ∧
    Nonlinearity (dillonFidesAd2Circuit.evalBitVec 6) 24 ∧
    AlgDegree (dillonFidesAd2Circuit.evalBitVec 6) 4 :=
  ⟨bijective_congr (fun x => (dillonFidesAd2_correct x).symm) fidesDillon_bijective,
   diffUniform_congr (fun x => (dillonFidesAd2_correct x).symm) fidesDillon_diffUniform_2,
   nonlinearity_congr (fun x => (dillonFidesAd2_correct x).symm) fidesDillon_nonlinearity_24,
   algDegree_congr (fun x => (dillonFidesAd2_correct x).symm) fidesDillon_algDegree_4⟩

def dillonEaAd2Circuit : Circuit where
  nIn := 6
  nOut := 6
  gates := [
    ⟨.and, 0, 1⟩,
    ⟨.and, 0, 2⟩,
    ⟨.and, 0, 3⟩,
    ⟨.and, 0, 4⟩,
    ⟨.and, 0, 5⟩,
    ⟨.and, 1, 2⟩,
    ⟨.and, 1, 3⟩,
    ⟨.and, 1, 4⟩,
    ⟨.and, 1, 5⟩,
    ⟨.and, 2, 3⟩,
    ⟨.and, 2, 4⟩,
    ⟨.and, 2, 5⟩,
    ⟨.and, 3, 4⟩,
    ⟨.and, 3, 5⟩,
    ⟨.and, 4, 5⟩,
    ⟨.xor, 0, 5⟩,
    ⟨.xor, 1, 4⟩,
    ⟨.xor, 1, 3⟩,
    ⟨.xor, 0, 2⟩,
    ⟨.xor, 6, 22⟩,
    ⟨.xor, 7, 21⟩,
    ⟨.xor, 0, 3⟩,
    ⟨.xor, 7, 27⟩,
    ⟨.xor, 4, 27⟩,
    ⟨.xor, 2, 3⟩,
    ⟨.xor, 21, 30⟩,
    ⟨.and, 13, 0⟩,
    ⟨.and, 13, 28⟩,
    ⟨.and, 13, 31⟩,
    ⟨.and, 13, 2⟩,
    ⟨.and, 17, 0⟩,
    ⟨.and, 17, 29⟩,
    ⟨.and, 17, 25⟩,
    ⟨.and, 17, 1⟩,
    ⟨.and, 12, 26⟩,
    ⟨.and, 12, 0⟩,
    ⟨.and, 12, 21⟩,
    ⟨.and, 10, 22⟩,
    ⟨.and, 10, 23⟩,
    ⟨.and, 10, 1⟩,
    ⟨.and, 7, 3⟩,
    ⟨.and, 18, 2⟩,
    ⟨.and, 18, 24⟩,
    ⟨.xor, 32, 36⟩,
    ⟨.xor, 4, 14⟩,
    ⟨.xor, 31, 50⟩,
    ⟨.xor, 17, 51⟩,
    ⟨.xor, 23, 52⟩,
    ⟨.xor, 10, 53⟩,
    ⟨.xor, 15, 54⟩,
    ⟨.xor, 19, 55⟩,
    ⟨.xor, 39, 56⟩,
    ⟨.xor, 41, 57⟩,
    ⟨.xor, 16, 51⟩,
    ⟨.xor, 20, 49⟩,
    ⟨.xor, 45, 59⟩,
    ⟨.xor, 60, 61⟩,
    ⟨.xor, 21, 57⟩,
    ⟨.xor, 12, 63⟩,
    ⟨.xor, 35, 64⟩,
    ⟨.xor, 46, 65⟩,
    ⟨.xor, 13, 16⟩,
    ⟨.xor, 46, 67⟩,
    ⟨.xor, 55, 68⟩,
    ⟨.xor, 7, 69⟩,
    ⟨.xor, 44, 70⟩,
    ⟨.xor, 0, 70⟩,
    ⟨.xor, 9, 18⟩,
    ⟨.xor, 67, 73⟩,
    ⟨.xor, 66, 74⟩,
    ⟨.xor, 50, 72⟩,
    ⟨.xor, 25, 71⟩,
    ⟨.xor, 53, 76⟩,
    ⟨.xor, 49, 76⟩,
    ⟨.xor, 37, 77⟩,
    ⟨.xor, 44, 78⟩,
    ⟨.xor, 8, 79⟩,
    ⟨.xor, 38, 81⟩,
    ⟨.xor, 42, 48⟩,
    ⟨.xor, 11, 84⟩,
    ⟨.xor, 34, 85⟩,
    ⟨.xor, 83, 86⟩,
    ⟨.xor, 40, 82⟩,
    ⟨.xor, 9, 15⟩,
    ⟨.xor, 43, 89⟩,
    ⟨.xor, 47, 90⟩,
    ⟨.xor, 88, 91⟩,
    ⟨.xor, 80, 89⟩,
    ⟨.xor, 39, 93⟩,
    ⟨.xor, 33, 94⟩,
    ⟨.xor, 3, 10⟩,
    ⟨.xor, 11, 12⟩,
    ⟨.xor, 96, 97⟩,
    ⟨.xor, 95, 98⟩
  ]
  outputs := [92, 99, 87, 62, 58, 75]

private def dillonEaAd2AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  #[2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 2],
  #[2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2],
  #[1, 1, 1, 2]
]

private def dillonEaAd2LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 1, 2],
  #[2, 3, 3, 2, 2, 3, 3, 2, 3, 2, 2, 2, 2, 2, 2, 2],
  #[2, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 4, 4, 5, 6, 10],
  #[11, 12, 13, 2, 3, 8, 9, 10, 10, 2, 3, 14, 11, 11, 12, 12],
  #[12, 13, 13, 14, 3, 4, 5, 15, 14, 2, 3, 4, 15, 13, 14, 15],
  #[2, 2, 3, 16]
]

theorem dillonEaAd2_metrics :
    dillonEaAd2Circuit.wf = true ∧
    dillonEaAd2Circuit.totalGates = 94 ∧
    dillonEaAd2Circuit.countAnd = 32 ∧
    dillonEaAd2Circuit.countXor = 62 ∧
    dillonEaAd2Circuit.countXnor = 0 ∧
    dillonEaAd2Circuit.countNot = 0 ∧
    dillonEaAd2Circuit.andDepth = 2 ∧
    dillonEaAd2Circuit.logicDepth = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace dillonEaAd2Circuit dillonEaAd2AdTrace 2 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace dillonEaAd2Circuit dillonEaAd2LdTrace 16 rfl rfl rfl rfl⟩

private def dillonEaAd2WireTrace : Array (Array (BitVec 64)) := #[
  #[0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64, 0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64, 0x8888888888888888#64, 0xa0a0a0a0a0a0a0a0#64, 0xaa00aa00aa00aa00#64, 0xaaaa0000aaaa0000#64, 0xaaaaaaaa00000000#64, 0xc0c0c0c0c0c0c0c0#64, 0xcc00cc00cc00cc00#64, 0xcccc0000cccc0000#64, 0xcccccccc00000000#64, 0xf000f000f000f000#64],
  #[0xf0f00000f0f00000#64, 0xf0f0f0f000000000#64, 0xff000000ff000000#64, 0xff00ff0000000000#64, 0xffff000000000000#64, 0x55555555aaaaaaaa#64, 0x3333cccc3333cccc#64, 0x33cc33cc33cc33cc#64, 0x5a5a5a5a5a5a5a5a#64, 0xbbbb4444bbbb4444#64, 0xf5f5f5f50a0a0a0a#64, 0x55aa55aa55aa55aa#64, 0xf50af50af50af50a#64, 0xaa5555aaaa5555aa#64, 0xff00ff00ff00ff0#64, 0x5aa55aa5a55aa55a#64],
  #[0x8888000088880000#64, 0xc4080000c4080000#64, 0x4884000084480000#64, 0xc0c00000c0c00000#64, 0xa0a0a0a000000000#64, 0xa05050a000000000#64, 0xb0b0404000000000#64, 0xc0c0c0c000000000#64, 0xc400c40008000800#64, 0x8800880088008800#64, 0x4400440088008800#64, 0x2222888800000000#64, 0x2288228800000000#64, 0x8888888800000000#64, 0xa000a000a000a000#64, 0xf0000000f0000000#64],
  #[0x5a0000005a000000#64, 0x2828a0a088880000#64, 0x3333ccccffff0000#64, 0x699696695aa5a55a#64, 0x996666995aa5a55a#64, 0xaaaa555569699696#64, 0xffff69699696#64, 0xf0000fff99696696#64, 0xf00f0ff99696696#64, 0xcfc0303f99696696#64, 0x47c0b83f1169ee96#64, 0x99669669aa55a55a#64, 0xd7d7a0a088880000#64, 0x11ee1ee1aa55a55a#64, 0xc639be4122dda55a#64, 0x9a95656a33c3cc3c#64],
  #[0x5695a96affc3003c#64, 0x9655a96a3f03003c#64, 0x3655096a9f03a03c#64, 0x3c3c00003c3c0000#64, 0x9c3ca0009c3ca000#64, 0x6c3cafff0555c696#64, 0xcc9c0f5fa5f56636#64, 0xee142dd7a5f56636#64, 0x6636a5f50f5fcc9c#64, 0x55aa000055aa0000#64, 0x6996000069960000#64, 0x5fc3096af695a03c#64, 0x55056939f0a0cc9c#64, 0x55af69931e4e2272#64, 0xffaf3c6c99c95a0a#64, 0x7d2dc9997828cc9c#64],
  #[0xf5ff39331e4e2272#64, 0xdd271ee499c95a0a#64, 0xd72d6399d228669c#64, 0x6d975ea499c95a0a#64, 0x1e004400d2008800#64, 0xdec084c012c048c0#64, 0x964484c0968848c0#64, 0xfbd3da640f4112ca#64, 0x132da799da286e9c#64, 0x5aaaf0005aaaf000#64, 0x788878885aaaf000#64, 0x88887888aaaaf000#64, 0x9ba5df1170829e9c#64, 0xaf55c93344e4d272#64, 0x6f9509f344e4d272#64, 0xab9d09f380ecd272#64],
  #[0x55aa55aaff00ff00#64, 0xcc00cc00cc00cc0#64, 0x596a596af3c0f3c0#64, 0xf2f75099732c21b2#64]
]

private def dillonEaAd2Table : Array (BitVec 6) := #[0#6, 30#6, 49#6, 45#6, 59#6, 34#6, 12#6, 23#6, 10#6, 21#6, 25#6, 17#6, 5#6, 58#6, 16#6, 57#6, 60#6, 1#6, 42#6, 26#6, 40#6, 18#6, 28#6, 41#6, 22#6, 46#6, 36#6, 4#6, 51#6, 43#6, 35#6, 32#6, 27#6, 48#6, 20#6, 50#6, 19#6, 52#6, 44#6, 2#6, 33#6, 13#6, 9#6, 61#6, 31#6, 24#6, 7#6, 29#6, 47#6, 38#6, 3#6, 8#6, 14#6, 11#6, 54#6, 55#6, 53#6, 63#6, 56#6, 37#6, 39#6, 6#6, 62#6, 15#6]
private def dillonEaAd2InvTable : Array (BitVec 6) := #[0#6, 17#6, 39#6, 50#6, 27#6, 12#6, 61#6, 46#6, 51#6, 42#6, 8#6, 53#6, 6#6, 41#6, 52#6, 63#6, 14#6, 11#6, 21#6, 36#6, 34#6, 9#6, 24#6, 7#6, 45#6, 10#6, 19#6, 32#6, 22#6, 47#6, 1#6, 44#6, 31#6, 40#6, 5#6, 30#6, 26#6, 59#6, 49#6, 60#6, 20#6, 23#6, 18#6, 29#6, 38#6, 3#6, 25#6, 48#6, 33#6, 2#6, 35#6, 28#6, 37#6, 56#6, 54#6, 55#6, 58#6, 15#6, 13#6, 4#6, 16#6, 43#6, 62#6, 57#6]
private def dillonEaAd2Fn (x : BitVec 6) : BitVec 6 := dillonEaAd2Table.getD x.toNat 0#6
private def dillonEaAd2InvFn (x : BitVec 6) : BitVec 6 := dillonEaAd2InvTable.getD x.toNat 0#6
private def dillonEaAd2SlicesLit : List (BitVec 64) := [0x9ba5df1170829e9c#64, 0xf2f75099732c21b2#64, 0xfbd3da640f4112ca#64, 0xc639be4122dda55a#64, 0x47c0b83f1169ee96#64, 0x5fc3096af695a03c#64]
private def dillonEaAd2Packed : Nat := 0xf3e062725383f3537360b0e0803262f1d07181f3d090d21022c34133214301b20232b3304242e16291c12281a2a013c39103a051119150a170c223b2d311e00

private theorem dillonEaAd2_slices_eq : dillonEaAd2SlicesLit = Circuit.funcToSlices 6 dillonEaAd2Fn := rfl

private theorem dillonEaAd2_eval_eq : ∀ x : BitVec 6, dillonEaAd2Circuit.evalBitVec 6 x = dillonEaAd2Fn x :=
  Circuit.evalBitVec_eq_of_sliceTrace dillonEaAd2Circuit 6 dillonEaAd2Fn dillonEaAd2WireTrace dillonEaAd2SlicesLit
    rfl rfl rfl rfl rfl dillonEaAd2_slices_eq

theorem dillonEaAd2_crypto :
    Bijective (dillonEaAd2Circuit.evalBitVec 6) ∧
    DiffUniform (dillonEaAd2Circuit.evalBitVec 6) 2 ∧
    Nonlinearity (dillonEaAd2Circuit.evalBitVec 6) 24 ∧
    AlgDegree (dillonEaAd2Circuit.evalBitVec 6) 4 := by
  have hbij : Bijective dillonEaAd2Fn :=
    bijective_of_inv dillonEaAd2Fn dillonEaAd2InvFn
      (fun x => beq_iff_eq.mp (allBV_sound 6 (fun v => dillonEaAd2InvFn (dillonEaAd2Fn v) == v) rfl x))
      (fun y => beq_iff_eq.mp (allBV_sound 6 (fun v => dillonEaAd2Fn (dillonEaAd2InvFn v) == v) rfl y))
  have hddt : DiffUniform dillonEaAd2Fn 2 :=
    diffUniform_of_ddtPack6 dillonEaAd2Fn dillonEaAd2Packed 2 (by decide) rfl rfl 1#6 30#6 (by decide) rfl
  have hnl : Nonlinearity dillonEaAd2Fn 24 :=
    nonlinearity_of_walsh6 dillonEaAd2Fn dillonEaAd2SlicesLit dillonEaAd2_slices_eq 24 (by decide) rfl 3#6 1#6 (by decide) rfl
  have hdeg : AlgDegree dillonEaAd2Fn 4 :=
    algDegree_of_mobius 6 dillonEaAd2Fn dillonEaAd2SlicesLit dillonEaAd2_slices_eq 4 rfl 0 (by decide) 15#6 rfl rfl
  exact ⟨bijective_congr (fun x => (dillonEaAd2_eval_eq x).symm) hbij,
         diffUniform_congr (fun x => (dillonEaAd2_eval_eq x).symm) hddt,
         nonlinearity_congr (fun x => (dillonEaAd2_eval_eq x).symm) hnl,
         algDegree_congr (fun x => (dillonEaAd2_eval_eq x).symm) hdeg⟩

end SboxAES108

import SboxAES108.CryptoProps

/-!
# Certified Optimal Involutory 8-Bit Tower-Field S-Boxes (`δ = 4, NL = 112, deg = 7`)
-/

namespace SboxAES108

def towerInvAd5Circuit : Circuit where
  nIn := 8
  nOut := 8
  gates := [
    ⟨.xor, 6, 7⟩,
    ⟨.xor, 2, 3⟩,
    ⟨.xor, 4, 5⟩,
    ⟨.xor, 0, 1⟩,
    ⟨.xor, 5, 7⟩,
    ⟨.xor, 1, 3⟩,
    ⟨.xor, 4, 6⟩,
    ⟨.xor, 0, 2⟩,
    ⟨.xor, 8, 10⟩,
    ⟨.xor, 9, 11⟩,
    ⟨.and, 7, 3⟩,
    ⟨.and, 6, 2⟩,
    ⟨.and, 8, 9⟩,
    ⟨.and, 5, 1⟩,
    ⟨.and, 4, 0⟩,
    ⟨.and, 10, 11⟩,
    ⟨.and, 12, 13⟩,
    ⟨.and, 14, 15⟩,
    ⟨.and, 16, 17⟩,
    ⟨.xor, 1, 5⟩,
    ⟨.xor, 24, 27⟩,
    ⟨.xor, 25, 28⟩,
    ⟨.xor, 19, 20⟩,
    ⟨.xor, 29, 30⟩,
    ⟨.xor, 9, 22⟩,
    ⟨.xor, 8, 23⟩,
    ⟨.xor, 32, 33⟩,
    ⟨.xor, 29, 34⟩,
    ⟨.and, 35, 31⟩,
    ⟨.xor, 10, 11⟩,
    ⟨.xor, 24, 37⟩,
    ⟨.xor, 26, 38⟩,
    ⟨.xor, 18, 19⟩,
    ⟨.xor, 39, 40⟩,
    ⟨.xor, 31, 41⟩,
    ⟨.xor, 36, 41⟩,
    ⟨.xor, 2, 39⟩,
    ⟨.xor, 6, 21⟩,
    ⟨.xor, 22, 45⟩,
    ⟨.xor, 44, 46⟩,
    ⟨.xor, 36, 47⟩,
    ⟨.xor, 35, 47⟩,
    ⟨.and, 42, 48⟩,
    ⟨.and, 49, 43⟩,
    ⟨.xor, 35, 48⟩,
    ⟨.xor, 36, 50⟩,
    ⟨.xor, 31, 50⟩,
    ⟨.xor, 47, 51⟩,
    ⟨.xor, 41, 50⟩,
    ⟨.xor, 55, 56⟩,
    ⟨.and, 41, 53⟩,
    ⟨.and, 52, 54⟩,
    ⟨.and, 55, 3⟩,
    ⟨.and, 55, 7⟩,
    ⟨.and, 56, 1⟩,
    ⟨.and, 56, 5⟩,
    ⟨.and, 57, 13⟩,
    ⟨.and, 57, 12⟩,
    ⟨.xor, 35, 59⟩,
    ⟨.xor, 31, 58⟩,
    ⟨.xor, 55, 66⟩,
    ⟨.xor, 56, 67⟩,
    ⟨.xor, 66, 67⟩,
    ⟨.xor, 57, 70⟩,
    ⟨.and, 66, 2⟩,
    ⟨.and, 66, 6⟩,
    ⟨.and, 68, 9⟩,
    ⟨.and, 68, 8⟩,
    ⟨.and, 67, 0⟩,
    ⟨.and, 67, 4⟩,
    ⟨.and, 69, 11⟩,
    ⟨.and, 69, 10⟩,
    ⟨.and, 70, 15⟩,
    ⟨.and, 70, 14⟩,
    ⟨.and, 71, 17⟩,
    ⟨.and, 71, 16⟩,
    ⟨.xor, 78, 80⟩,
    ⟨.xor, 74, 80⟩,
    ⟨.xor, 75, 81⟩,
    ⟨.xor, 79, 81⟩,
    ⟨.xor, 64, 72⟩,
    ⟨.xor, 85, 88⟩,
    ⟨.xor, 64, 76⟩,
    ⟨.xor, 84, 90⟩,
    ⟨.xor, 65, 73⟩,
    ⟨.xor, 86, 92⟩,
    ⟨.xor, 65, 77⟩,
    ⟨.xor, 87, 94⟩,
    ⟨.xor, 83, 86⟩,
    ⟨.xor, 61, 96⟩,
    ⟨.xor, 63, 87⟩,
    ⟨.xor, 83, 98⟩,
    ⟨.xor, 60, 85⟩,
    ⟨.xor, 82, 100⟩,
    ⟨.xor, 62, 82⟩,
    ⟨.xor, 84, 102⟩
  ]
  outputs := [95, 99, 93, 97, 91, 103, 89, 101]

private def towerInvAd5AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
  #[1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1],
  #[2, 1, 3, 3, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4],
  #[4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5],
  #[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
  #[5, 5, 5, 5, 5, 5, 5, 5]
]

private def towerInvAd5LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 3, 1, 3, 4, 3, 5],
  #[2, 3, 4, 5, 6, 2, 3, 4, 2, 5, 6, 7, 5, 2, 3, 6],
  #[7, 7, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10],
  #[11, 11, 11, 11, 12, 12, 12, 13, 12, 12, 13, 13, 12, 12, 13, 13],
  #[13, 13, 14, 14, 14, 14, 14, 14, 13, 15, 13, 15, 13, 15, 13, 15],
  #[15, 16, 15, 16, 15, 16, 15, 16]
]

theorem towerInvAd5_metrics :
    towerInvAd5Circuit.wf = true ∧
    towerInvAd5Circuit.totalGates = 96 ∧
    towerInvAd5Circuit.countAnd = 32 ∧
    towerInvAd5Circuit.countXor = 64 ∧
    towerInvAd5Circuit.countXnor = 0 ∧
    towerInvAd5Circuit.countNot = 0 ∧
    towerInvAd5Circuit.andDepth = 5 ∧
    towerInvAd5Circuit.logicDepth = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace towerInvAd5Circuit towerInvAd5AdTrace 5 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace towerInvAd5Circuit towerInvAd5LdTrace 16 rfl rfl rfl rfl⟩

private def towerInvAd5WireTrace : Array (Array (BitVec 256)) := #[
  #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#256, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc#256, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00#256, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000#256, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000#256, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256, 0xffffffffffffffffffffffffffffffff0000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000#256, 0x6666666666666666666666666666666666666666666666666666666666666666#256, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000#256, 0x33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc#256, 0xffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000#256, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a#256],
  #[0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000#256, 0x6996699669966996699669966996699669966996699669966996699669966996#256, 0xff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000#256, 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000#256, 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000#256, 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000#256, 0x666666660000000066666666000000006666666600000000666666660000#256, 0x33cc33cc0000000033cc33cc33cc33cc0000000033cc33cc00000000#256, 0x5a5a00005a5a5a5a00005a5a000000005a5a00005a5a5a5a00005a5a0000#256, 0x699669960000699600000000699669960000000069960000699669960000#256, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc#256, 0x33333333ff00ff0033333333ff00ff0000ff00ffcccccccc00ff00ffcccccccc#256, 0x33336969ff00a55a69693333a55aff0000ff5aa5cccc96965aa500ff9696cccc#256, 0xf0f0f0f0f0f0f0f00ff00ff00ff00ff0ff00ff00ff00ff000000000000000000#256, 0xc3c399990ff055aa66993cc3aaaaf0f0ffffa5a533cc69965aa500ff9696cccc#256],
  #[0xa55a0ff0a55a0ff0a55a0ff0a55a0ff0a55a0ff0a55a0ff0a55a0ff0a55a0ff0#256, 0x666666660000ffff99999999ffffffff99999999ffff0000666666660000#256, 0xa55a6996c33c0ff05aa596693cc3f00f5aa596693cc3f00fa55a6996c33c0ff0#256, 0x966900ff3c3caaaa33cca55a99990f0f5a5accccf00f6699ffff696955aac33c#256, 0x824100990c3000aa22882442888800005a5a8484300c60905aa500691482c00c#256, 0x6666999999996666666699999999666666669999999966666666999999996666#256, 0x66669999aa5555aa66669999aa5555aa55aaaa559999666655aaaa5599996666#256, 0x6666f00fc3c355aa0ff09999aa553c3c3c3caa5599990ff055aac3c3f00f6666#256, 0xff00ff00ff00ff0ff00ff00ff00ff00f0f0f0f0f0f0f0f00000000000000000#256, 0x6996ffffcc335a5af0f066995555c33ccccc5aa56969ff0055aac3c3f00f6666#256, 0xaa556666c3c30ff096695a5affff33cc3333ff005aa596960f0fc33c6699aaaa#256, 0xebd7ff66c0035af0d27842dbddddc33c9696de2159659f900f0fc3aae48da66a#256, 0x969600ff3333a55aff0069695aa5cccccccc5aa56969ff00a55a333300ff9696#256, 0x33333333ffffffffcccccccc0000000033333333ffffffffcccccccc00000000#256, 0x999933335555ffff6666ccccaaaa0000999933335555ffff6666ccccaaaa0000#256, 0xf0f33cc66665aa59966a5a5f00fcccc555569963c3c00ffc33cffffaa559696#256],
  #[0x8d4e33556a565a0fbbee81e77887cccc0f0fed120c30606f9999ff96bed7569a#256, 0x996633335a5af00faaaa00ff6996c3c30f0fa55acc3366663cc39696ffff55aa#256, 0x8844224442420a0092680042788700cc0303ed00082000060909c3142691028a#256, 0x8946332240025000822800db4994c30006068400482106000c038282e48d042a#256, 0x1b2733aa566af0a5882224bde11ec3c3555521defc3f06f6666696ffeb7d95a6#256, 0xa0522dd4e720aaab0e02400f00f00cc59596984382c609653acc37d3213c286#256, 0x4b87bbdd4db25faaf4f13c81d22df03cfcfc48a53bec699053acc3ebb007ce46#256, 0x864900ee26640aa51b4ea57eb99b0fcc5353ed96741d06ffcf3f7d7d4ed892bc#256, 0xe1d2ddbb8e71505a629866db2dd2c3f0cfcfb7a56149ff065ca300d7d69e64ec#256, 0x679bdd55a8155aff79d6c3a59449cc3c9c9c5a331554f9f9939c7daa9846f650#256, 0x80422dd4c320a0ab0e024005005000c484848842828600051a8c34130034206#256, 0xb073388442250a080202481c00cc00054540084382c0090422482eba0058406#256, 0x8600000026000a001b00a500b9000f005300ed0074000600cf007d004e009200#256, 0x864900ee26640aa51b4ea57eb99b0fcc00000000000000000000000000000000#256, 0xc0c0cc888c404048408844c80cc0c0c0cccc84844048cc044c8000c4c48c44cc#256, 0xe1d2ddbb00000000629866db00000000cfcfb7a5000000005ca300d700000000#256],
  #[0x23881144200412cc31c403841048000c108c1200114431c8138c318810443240#256, 0xa8155aff000000009449cc3c9c9c5a3300000000939c7daa00000000#256, 0x9d6e3377781efa0ab3ec81db5995cf0f0e0ecc48c8236609bddbeb82f5af473a#256, 0xcbc7bb4443c25fa0d67918c3faaff0fcb7b7ed211be409960b0dc3bea6958eca#256, 0x1b2733995e7af0afa8a224a5e00ec0c35d5d21debc3e60f672e496ffbb77d586#256, 0x2a1566ffcdb30ffab4e17e18d77d330c78785a847aadf69057aec369700bea26#256, 0x56a988333bdca5aa65959918a33a3ff3b9b92169d3c76f9fb6d6283c533ac9f0#256, 0x3132556693c9ff551c435abd3773f3cf25257b5ac6939666254a5596cb7c3fa0#256, 0x906030707010f000b0e080d05090c0000000c040c0206000b0d0e080f0a04030#256, 0x9d6e3377781efa0a00000000000000000e0ecc48c82366090000000000000000#256, 0xb2003900e7000a008a004a0000000c00d5001d00c3000f002e006f00b700580#256, 0xa8a224a5e00ec0c35d5d21debc3e60f60000000000000000#256, 0x8a82aa0002820aa082280882aaaaa0a8a2a2a8200aa008820a0882aaa2808a8a#256, 0xcbc7000043c20000d6790000faaf0000b7b700001be400000b0d0000a6950000#256, 0x2204666644220662246066004664220460604204622466004626426060026226#256, 0x66ffcdb3000000007e18d77d000000005a847aad00000000c369700b0000#256],
  #[0x520808121a58000a40101818021a1a521818004852424a1a12520818521a4850#256, 0x88330000a5aa65950000a33a00000000216900006f9fb6d60000533a0000#256, 0x2112410601806914080248942112618621046912409200062102419649142980#256, 0x556693c900001c4300000000f3cf252500000000966600005596cb7c0000#256, 0x700c6e745e7a066864707e18447e38567878424c30662c1a54744a7832182a76#256, 0x59280b82142800aa48b01cb8021a1a92154801985e724aea10b20ee8596a4dd0#256, 0x88330000a5aacd3724a54334c0c35d5d00b7bc3e0f69b6d60000533a0000#256, 0xeecccdb3a5aa65957e187447000000007bed7aad6f9fb6d6c36923310000#256, 0xb3e821345014e2cc8124835440d8c00c108cd240d16451c8a35cd108e0e47270#256, 0xeac02ab6443ce266c9949fec42c2da9e05c4d3d88f161b22b3eedfe0b98e3fa0#256, 0xa90abb442286186cb3ec0b06bae2a0a4b22eba201be4394a1984b322b2c4b8ca#256, 0xd906d5307cfc1e04d79c751efe9c98f2ca56f86c2b8215504df0f95a80dc92bc#256, 0x9d6e3377d00ba0f5000000009449cc3c9292967bc8236609939c7daa00000000#256, 0x9d6ebb44d00b055fcd3724a5d77d0cffcfcf96cc741d6960254a7daa533a0000#256, 0xcbc70000ebd75affd67900006ee6cc3c2b2b5a331be4000098917daaa6950000#256, 0xcbc7eecc2664ff55b3ec7e181aa1cc3c2b2b21de61496f9f2e47bec385a40000#256],
  #[0xdd5593c9a5aad17424a54334330c787800b7bc3e990fb6d6559698460000#256, 0x8649ddbbb5adaf0fca3a81dbfaaf3cc0787800b7bc3e990fb6d6559698460000#256, 0xe1d23377cdb3a5aa070d18c374470000cfcfcc487aad6f9fea75c3be23310000#256, 0xe1d266115e7aa5aa1b4e18c37447f3cfeaeacc487aadf9f9ea759628e84d0000#256, 0xdf280b8232280aaa53b0b9b8bb1a15924648ec982a724ceadfb273e8176adfd0#256, 0xfe3a4a8433a863be5bb2f12c9a087414674c858a6ae04cecfeb0327e5e7ef650#256, 0xe1d28d8e8dc0295c488a0c5c2dd2a146edc8ed9600dacc026d8241528d986d4c#256, 0x91dee3fad3ba2f342cfa724469ac991095b0afda30bce01839f60b2abf80473a#256]
]

private def towerInvAd5TCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x20#8 | ⟨1, _⟩ => 0x6a#8 | ⟨2, _⟩ => 0x9b#8 | ⟨3, _⟩ => 0xce#8 | ⟨4, _⟩ => 0x91#8 | ⟨5, _⟩ => 0x3a#8 | ⟨6, _⟩ => 0x96#8 | ⟨7, _⟩ => 0x23#8
private def towerInvAd5TInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0xff#8 | ⟨1, _⟩ => 0x7e#8 | ⟨2, _⟩ => 0xd1#8 | ⟨3, _⟩ => 0x6a#8 | ⟨4, _⟩ => 0x35#8 | ⟨5, _⟩ => 0x01#8 | ⟨6, _⟩ => 0x17#8 | ⟨7, _⟩ => 0xda#8
private def towerInvAd5Iso : LinIso 8 := mkLinIso8 towerInvAd5TCols towerInvAd5TInvCols rfl rfl
private def towerInvAd5InvIso : LinIso 8 := mkLinIso8 towerInvAd5TInvCols towerInvAd5TCols rfl rfl
private def towerInvAd5Spec (x : BitVec 8) : BitVec 8 := towerInvAd5InvIso.fn (aesInv (towerInvAd5Iso.fn x))
private def towerInvAd5SlicesLit : List (BitVec 256) := [0xcbc7eecc2664ff55b3ec7e181aa1cc3c2b2b21de61496f9f2e47bec385a40000#256, 0xe1d266115e7aa5aa1b4e18c37447f3cfeaeacc487aadf9f9ea759628e84d0000#256, 0x9d6ebb44d00b055fcd3724a5d77d0cffcfcf96cc741d6960254a7daa533a0000#256, 0x8649ddbbb5adaf0fca3a81dbfaaf3cc0787800b7bc3e990fb6d6559698460000#256, 0xd906d5307cfc1e04d79c751efe9c98f2ca56f86c2b8215504df0f95a80dc92bc#256, 0x91dee3fad3ba2f342cfa724469ac991095b0afda30bce01839f60b2abf80473a#256, 0xeac02ab6443ce266c9949fec42c2da9e05c4d3d88f161b22b3eedfe0b98e3fa0#256, 0xfe3a4a8433a863be5bb2f12c9a087414674c858a6ae04cecfeb0327e5e7ef650#256]

private theorem towerInvAd5_slices_spec : towerInvAd5SlicesLit = Circuit.funcToSlices 8 towerInvAd5Spec := rfl

theorem towerInvAd5_eval_eq : ∀ x : BitVec 8, towerInvAd5Circuit.evalBitVec 8 x = towerInvAd5Spec x :=
  Circuit.evalBitVec_eq_of_sliceTrace towerInvAd5Circuit 8 towerInvAd5Spec towerInvAd5WireTrace towerInvAd5SlicesLit
    rfl rfl rfl rfl rfl towerInvAd5_slices_spec

theorem towerInvAd5_crypto :
    Bijective (towerInvAd5Circuit.evalBitVec 8) ∧
    Involutory (towerInvAd5Circuit.evalBitVec 8) ∧
    DiffUniform (towerInvAd5Circuit.evalBitVec 8) 4 ∧
    Nonlinearity (towerInvAd5Circuit.evalBitVec 8) 112 ∧
    AlgDegree (towerInvAd5Circuit.evalBitVec 8) 7 := by
  have hinv : Involutory towerInvAd5Spec := fun x => by
    simp only [towerInvAd5Spec, towerInvAd5Iso, towerInvAd5InvIso, mkLinIso8]
    have h1 : applyLin8 towerInvAd5TCols (applyLin8 towerInvAd5TInvCols (aesInv (applyLin8 towerInvAd5TCols x))) =
        aesInv (applyLin8 towerInvAd5TCols x) := towerInvAd5Iso.right_inv _
    rw [h1, aesInv_aesInv]
    exact towerInvAd5Iso.left_inv x
  have hbij : Bijective towerInvAd5Spec := bijective_of_involutory towerInvAd5Spec hinv
  have hddt : DiffUniform towerInvAd5Spec 4 :=
    affine_equiv_diffUniform aesInv towerInvAd5Spec towerInvAd5Iso towerInvAd5InvIso 0#8 0#8 4
      (fun x => by simp [towerInvAd5Spec]) aesInv_diffUniform_4
  have hnl : Nonlinearity towerInvAd5Spec 112 :=
    affine_equiv_nonlinearity8 aesInv towerInvAd5Spec towerInvAd5Iso towerInvAd5InvIso 0#8 0#8 112
      (fun x => by simp [towerInvAd5Spec]) aesInv_nonlinearity_112
  have hdeg : AlgDegree towerInvAd5Spec 7 :=
    algDegree_of_mobius 8 towerInvAd5Spec towerInvAd5SlicesLit towerInvAd5_slices_spec 7 rfl 0 (by decide) 254#8 rfl rfl
  exact ⟨bijective_congr (fun x => (towerInvAd5_eval_eq x).symm) hbij,
         involutory_congr (fun x => (towerInvAd5_eval_eq x).symm) hinv,
         diffUniform_congr (fun x => (towerInvAd5_eval_eq x).symm) hddt,
         nonlinearity_congr (fun x => (towerInvAd5_eval_eq x).symm) hnl,
         algDegree_congr (fun x => (towerInvAd5_eval_eq x).symm) hdeg⟩

def towerInvAd4Circuit : Circuit where
  nIn := 8
  nOut := 8
  gates := [
    ⟨.xor, 6, 7⟩,
    ⟨.xor, 2, 3⟩,
    ⟨.xor, 4, 5⟩,
    ⟨.xor, 0, 1⟩,
    ⟨.xor, 5, 7⟩,
    ⟨.xor, 1, 3⟩,
    ⟨.xor, 4, 6⟩,
    ⟨.xor, 0, 2⟩,
    ⟨.xor, 8, 10⟩,
    ⟨.xor, 9, 11⟩,
    ⟨.and, 7, 3⟩,
    ⟨.and, 6, 2⟩,
    ⟨.and, 8, 9⟩,
    ⟨.and, 5, 1⟩,
    ⟨.and, 4, 0⟩,
    ⟨.and, 10, 11⟩,
    ⟨.and, 12, 13⟩,
    ⟨.and, 14, 15⟩,
    ⟨.and, 16, 17⟩,
    ⟨.xor, 0, 4⟩,
    ⟨.xor, 25, 27⟩,
    ⟨.xor, 23, 28⟩,
    ⟨.xor, 1, 5⟩,
    ⟨.xor, 21, 30⟩,
    ⟨.xor, 14, 15⟩,
    ⟨.xor, 12, 13⟩,
    ⟨.xor, 20, 25⟩,
    ⟨.xor, 22, 24⟩,
    ⟨.xor, 29, 35⟩,
    ⟨.xor, 24, 33⟩,
    ⟨.xor, 18, 32⟩,
    ⟨.xor, 19, 34⟩,
    ⟨.xor, 37, 39⟩,
    ⟨.xor, 26, 38⟩,
    ⟨.xor, 34, 41⟩,
    ⟨.xor, 26, 31⟩,
    ⟨.xor, 29, 43⟩,
    ⟨.and, 36, 40⟩,
    ⟨.and, 44, 42⟩,
    ⟨.xor, 35, 43⟩,
    ⟨.xor, 40, 42⟩,
    ⟨.xor, 36, 46⟩,
    ⟨.xor, 36, 45⟩,
    ⟨.xor, 40, 46⟩,
    ⟨.xor, 40, 45⟩,
    ⟨.and, 48, 49⟩,
    ⟨.and, 42, 50⟩,
    ⟨.and, 47, 51⟩,
    ⟨.and, 44, 52⟩,
    ⟨.xor, 36, 55⟩,
    ⟨.xor, 40, 53⟩,
    ⟨.xor, 57, 58⟩,
    ⟨.xor, 48, 54⟩,
    ⟨.xor, 46, 60⟩,
    ⟨.xor, 58, 61⟩,
    ⟨.xor, 47, 56⟩,
    ⟨.xor, 46, 63⟩,
    ⟨.xor, 60, 63⟩,
    ⟨.xor, 59, 65⟩,
    ⟨.xor, 57, 64⟩,
    ⟨.and, 64, 3⟩,
    ⟨.and, 64, 7⟩,
    ⟨.and, 57, 2⟩,
    ⟨.and, 57, 6⟩,
    ⟨.and, 67, 9⟩,
    ⟨.and, 67, 8⟩,
    ⟨.and, 61, 1⟩,
    ⟨.and, 61, 5⟩,
    ⟨.and, 58, 0⟩,
    ⟨.and, 58, 4⟩,
    ⟨.and, 62, 11⟩,
    ⟨.and, 62, 10⟩,
    ⟨.and, 65, 13⟩,
    ⟨.and, 65, 12⟩,
    ⟨.and, 59, 15⟩,
    ⟨.and, 59, 14⟩,
    ⟨.and, 66, 17⟩,
    ⟨.and, 66, 16⟩,
    ⟨.xor, 80, 82⟩,
    ⟨.xor, 81, 83⟩,
    ⟨.xor, 82, 84⟩,
    ⟨.xor, 83, 85⟩,
    ⟨.xor, 71, 73⟩,
    ⟨.xor, 87, 90⟩,
    ⟨.xor, 79, 87⟩,
    ⟨.xor, 77, 92⟩,
    ⟨.xor, 76, 78⟩,
    ⟨.xor, 86, 94⟩,
    ⟨.xor, 70, 86⟩,
    ⟨.xor, 72, 96⟩,
    ⟨.xor, 69, 73⟩,
    ⟨.xor, 89, 98⟩,
    ⟨.xor, 68, 72⟩,
    ⟨.xor, 88, 100⟩,
    ⟨.xor, 75, 79⟩,
    ⟨.xor, 89, 102⟩,
    ⟨.xor, 74, 78⟩,
    ⟨.xor, 88, 104⟩
  ]
  outputs := [93, 103, 91, 99, 95, 105, 97, 101]

private def towerInvAd4AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1],
  #[1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
]

private def towerInvAd4LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 3, 1, 3, 4, 1, 2],
  #[2, 2, 3, 3, 5, 3, 3, 4, 5, 4, 5, 4, 5, 6, 6, 5],
  #[6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 10, 9, 10, 11, 9],
  #[10, 10, 11, 11, 11, 11, 10, 10, 12, 12, 11, 11, 10, 10, 12, 12],
  #[11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 13, 14, 13, 14],
  #[13, 14, 13, 14, 13, 14, 13, 14, 13, 14]
]

theorem towerInvAd4_metrics :
    towerInvAd4Circuit.wf = true ∧
    towerInvAd4Circuit.totalGates = 98 ∧
    towerInvAd4Circuit.countAnd = 33 ∧
    towerInvAd4Circuit.countXor = 65 ∧
    towerInvAd4Circuit.countXnor = 0 ∧
    towerInvAd4Circuit.countNot = 0 ∧
    towerInvAd4Circuit.andDepth = 4 ∧
    towerInvAd4Circuit.logicDepth = 14 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace towerInvAd4Circuit towerInvAd4AdTrace 4 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace towerInvAd4Circuit towerInvAd4LdTrace 14 rfl rfl rfl rfl⟩

private def towerInvAd4WireTrace : Array (Array (BitVec 256)) := #[
  #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#256, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc#256, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00#256, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000#256, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000#256, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256, 0xffffffffffffffffffffffffffffffff0000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000#256, 0x6666666666666666666666666666666666666666666666666666666666666666#256, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000#256, 0x33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc#256, 0xffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000#256, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a#256],
  #[0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000#256, 0x6996699669966996699669966996699669966996699669966996699669966996#256, 0xff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000#256, 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000#256, 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000#256, 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000#256, 0x666666660000000066666666000000006666666600000000666666660000#256, 0x33cc33cc0000000033cc33cc33cc33cc0000000033cc33cc00000000#256, 0x5a5a00005a5a5a5a00005a5a000000005a5a00005a5a5a5a00005a5a0000#256, 0x699669960000699600000000699669960000000069960000699669960000#256, 0x5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa#256, 0x5555f0f05555f0f00f0faaaa0f0faaaa5555f0f05555f0f00f0faaaa0f0faaaa#256, 0x555596963333f0f00f0fcccc6969aaaa555596963333f0f00f0fcccc6969aaaa#256, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc#256, 0xffffffffccccccccffffffffccccccccffffffffccccccccffffffffcccccccc#256],
  #[0x5a5aa5a55a5aa5a5a5a55a5aa5a55a5a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a#256, 0x33cc33cccc33cc3333cc33cccc33cc33cc33cc3333cc33cccc33cc3333cc33cc#256, 0x5a5a00005a5a55aa0ff055aa0ff00ff055aa0ff055aa5a5a00005a5a0000#256, 0xaaaa0000996633ccaaaa0000996633cc996633ccaaaa0000996633ccaaaa0000#256, 0xffff9696aa55c33ca5a5ccccf00f9966cc33a55a9999f0f09669ff00c3c3aaaa#256, 0x33cc33ccffffffff33cc33ccffffffffffffffff33cc33ccffffffff33cc33cc#256, 0xa55a5aa5a55a5aa55aa5a55a5aa5a55a5a5aa5a55a5aa5a5a5a55a5aa5a55a5a#256, 0xf0f0aaaaf0f0aaaa55aa0ff055aa0ff0ff00a55aff00a55a5a5a00005a5a0000#256, 0xc33c99660f0f555566663c3caa55f00f00ff5aa5cccc9696a5a5ffff699633cc#256, 0xa55a3333cccc5aa53333a55a5aa5cccc33cca5a55a5acc33a5a533cccc335a5a#256, 0xa55a6969cccc00ff6699aaaa0f0fc33c3c3cf00f55aa9999ffff33cc96695a5a#256, 0xffff9669a55acccc9669ffffcccca55a9669ffffcccca55affff9669a55acccc#256, 0xaaaa00ff96693c3c99663333a5a50ff0c33c6969ffff55aaf0f05aa5cc336666#256, 0xc33c90060a05411424240c0ca005900600330000888890908421ff0041822288#256, 0xa00a00698448003c0000222205050330003c600955aa1188f0f0128484214242#256, 0x555596693c3cff003cc3ffff55aa96960f0fcc336666a55a6699a5a50ff0cccc#256],
  #[0x6666f00fc3c355aa00ff9696a55a33333cc3aaaa99660f0f5a5acc33ffff6996#256, 0x5ff596ff2e1dc300a5a5eeeef50a9a56cc0fc553cc33e1786699ed8447e2e8e8#256, 0x3cc30690a05082288181c0c0500a0960cc00a55a111160601248000082418822#256, 0x6336990f8b47556966661e1eaf50f33f00c33aac9966871e5555ed7bedb7718e#256, 0x960050a1441424230300a50600900cc5aa544440606218400ff28141144#256, 0x4664900f0201410000a58686a50a12120c038002882201084218cc0047e26880#256, 0x244200008040002800818080000a01200c00a00a110000001248000082410802#256, 0x411490090804550024421e1e05009216000308200066851a4411a5210db0408c#256, 0x60040814000042303000000000000c482144440402208000a508100044#256, 0xbeeb069fa251963c81e7d2d2f50f0b70cc30ad7a99ff75ead2785a21ce73ea26#256, 0x855809690d0e145566c3baba0f5fe21d0cfcdaa744ee979ee7bd33ff2e745b4c#256, 0x3bb30ff6af5f8269e7246868fa50e96dc0cc77dddd11e27435c569dee007b16a#256, 0x4224f00f43835582007e1616a550321330c30aa088660f0f4812cc337dbe6194#256, 0xe22ef066c7cb55be007e3434a055312330ff6aa9ddcc1e87b8e2deb7f99f23d6#256, 0x6776f90fcac541eb66bd8e8eaf0ad33e3c03b00e992289195f5fed48d7eb789a#256, 0x555596093834eb003c81cfcf55aa96960f0384122222a1584619a50007e0cc88#256],
  #[0xf55f9660bc7ceb3c3c81eded50af95a60f3fe41b7788b0d0b6e9b78483c18eca#256, 0x177166067bb7be823cffd9d9f0faa4853fc08eb2aa44ae570e0b69337a5ead1c#256, 0x2cc269f0d4e83cebdbdbb1b10aaa4de8ff0cf96f77554c233bce00ed9a591c76#256, 0x4bb490ff1e2d7d00bd663f3fa5a09ed6c30f4961ee77c53a6491eda54db264ec#256, 0xf5009600bc00eb003c00ed00500095000f00e4007700b000b600b70083008e00#256, 0xf55f9660bc7ceb3c3c81eded50af95a600000000000000000000000000000000#256, 0xb0e00090a050903080e0d0d0f0000070c030a07090f070e0d0705020c070e020#256, 0xbeeb069fa251963c0000000000000000cc30ad7a99ff75ea0000000000000000#256, 0xbb000f00e200d000d600f3005a00ed0030009600e70053004900da00db004e0#256, 0xbd663f3fa5a09ed6c30f4961ee77c53a0000000000000000#256, 0xc00cc044c4c8448c004c04048044000000cc4888cccc0c8488c0cc84c88c00c4#256, 0xe22ef06600000000007e34340000000030ff6aa900000000b8e2deb700000000#256, 0x80080828080a00002282aaaa0a0aa20808a88aa200aa828aa2a822aa2a200a08#256, 0x855800000d0e000066c300000f5f00000cfc000044ee0000e7bd00002e740000#256, 0x6666600642444062662406062602422624022006002200004646644046626002#256, 0xf90fcac5000000008e8eaf0a00000000b00e992200000000ed48d7eb0000#256],
  #[0x134022043384328030cc11c830c8208433c002802244224402082100324c210c#256, 0x7bb7be8200000000f0faa4853fc08eb2000000000e0b693300000000#256, 0x1a120a520a5a0248420048485a50484840485258581042501040485a4002104a#256, 0xff600008269e7240000fa500000000077dd0000e27435c50000e0070000#256, 0x2882699040802882499221900882498069046906611448022986008408100816#256, 0x69f0d4e80000dbdb000000004de8ff0c000000004c23000000ed9a590000#256, 0x952285639de30c872cc59806a9868cc738850d87a5460141248695a724e3146#256, 0xff67bb73cebe72400000aaaa4853fc0f96f0000e2743bce6933e0070000#256, 0x329063c24ada2aca0b9269d852d201c8294c3b5e39040a5239c648de4812185c#256, 0x6606d4e882693cff0000fa504de8ff0c77dd0000ae5735c500ed7a5e0000#256, 0xbeeb069fa251963cbd663f3fa5a09ed60f3fe41b7788b0d00000000000000000#256, 0xbeeb0969d9e6aad75a423f3faf0a3a5330ff1d74778852a43bce6933e0070000#256, 0xf6f9b1723cebe7248e8ea5a0a4853fc049619922e2743bce847b37ec0000#256, 0x8558f6f9bc7c3ceb81e78e8eaaffa485333c4961ddcce274dc73847b19980000#256, 0xe66e682e4a4e406244a6acac2c08e02e2caaaaa40088828ae4ee46ea6c426a0a#256, 0xef3c4078739070aa366af52c469088e25f22fa7c7adce29ef6a62fb01e0c5b4c#256],
  #[0xb9b228c6998ea0f8f22c89509a9868bcb3b8f0a8eaa410f4c238397ab23ed166#256, 0xb202283697aeadf8ff4c86609f38666cb0b8f9c8e4d415c4c6a834dabf8ed586#256, 0xf55f9660bc7ceb3c81e7d2d2f50f0b70c30f4961ee77c53a0000000000000000#256, 0xf55ff06668946955bd18d2d20f5f46983c033ebcee776b6d35c500ed7a5e0000#256, 0xfeb096f0b220e6003160e23055a09bd00c00ed607970b530b290baa08eb08ae0#256, 0xcc20f532f8faccca3af28be807729a18254cd63e4074bf628b56f27ec6a292bc#256, 0xe22e0969cac50000007ebabaaf0a000030ffdaa799220000b8e233ffd7eb0000#256, 0xe22e6f6f1e2d82693c81baba555a4de8cff3ad7a9922ae578d273312adb50000#256, 0xa66aa042868c04ee66680202a646422624ce688eccee0c84ce86a8c48eee60c6#256, 0x94fac380cc562e246dfa6bdaf49443ee0d8253d0f5ea06d6f740e01ac6fc789a#256]
]

private def towerInvAd4TCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x24#8 | ⟨1, _⟩ => 0x88#8 | ⟨2, _⟩ => 0x3d#8 | ⟨3, _⟩ => 0x8f#8 | ⟨4, _⟩ => 0x75#8 | ⟨5, _⟩ => 0x84#8 | ⟨6, _⟩ => 0xd1#8 | ⟨7, _⟩ => 0x3f#8
private def towerInvAd4TInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0xff#8 | ⟨1, _⟩ => 0x84#8 | ⟨2, _⟩ => 0x71#8 | ⟨3, _⟩ => 0x53#8 | ⟨4, _⟩ => 0xa9#8 | ⟨5, _⟩ => 0x70#8 | ⟨6, _⟩ => 0x47#8 | ⟨7, _⟩ => 0x51#8
private def towerInvAd4Iso : LinIso 8 := mkLinIso8 towerInvAd4TCols towerInvAd4TInvCols rfl rfl
private def towerInvAd4InvIso : LinIso 8 := mkLinIso8 towerInvAd4TInvCols towerInvAd4TCols rfl rfl
private def towerInvAd4Spec (x : BitVec 8) : BitVec 8 := towerInvAd4InvIso.fn (aesInv (towerInvAd4Iso.fn x))
private def towerInvAd4SlicesLit : List (BitVec 256) := [0x8558f6f9bc7c3ceb81e78e8eaaffa485333c4961ddcce274dc73847b19980000#256, 0xe22e6f6f1e2d82693c81baba555a4de8cff3ad7a9922ae578d273312adb50000#256, 0xbeeb0969d9e6aad75a423f3faf0a3a5330ff1d74778852a43bce6933e0070000#256, 0xf55ff06668946955bd18d2d20f5f46983c033ebcee776b6d35c500ed7a5e0000#256, 0xef3c4078739070aa366af52c469088e25f22fa7c7adce29ef6a62fb01e0c5b4c#256, 0x94fac380cc562e246dfa6bdaf49443ee0d8253d0f5ea06d6f740e01ac6fc789a#256, 0xb202283697aeadf8ff4c86609f38666cb0b8f9c8e4d415c4c6a834dabf8ed586#256, 0xcc20f532f8faccca3af28be807729a18254cd63e4074bf628b56f27ec6a292bc#256]

private theorem towerInvAd4_slices_spec : towerInvAd4SlicesLit = Circuit.funcToSlices 8 towerInvAd4Spec := rfl

theorem towerInvAd4_eval_eq : ∀ x : BitVec 8, towerInvAd4Circuit.evalBitVec 8 x = towerInvAd4Spec x :=
  Circuit.evalBitVec_eq_of_sliceTrace towerInvAd4Circuit 8 towerInvAd4Spec towerInvAd4WireTrace towerInvAd4SlicesLit
    rfl rfl rfl rfl rfl towerInvAd4_slices_spec

theorem towerInvAd4_crypto :
    Bijective (towerInvAd4Circuit.evalBitVec 8) ∧
    Involutory (towerInvAd4Circuit.evalBitVec 8) ∧
    DiffUniform (towerInvAd4Circuit.evalBitVec 8) 4 ∧
    Nonlinearity (towerInvAd4Circuit.evalBitVec 8) 112 ∧
    AlgDegree (towerInvAd4Circuit.evalBitVec 8) 7 := by
  have hinv : Involutory towerInvAd4Spec := fun x => by
    simp only [towerInvAd4Spec, towerInvAd4Iso, towerInvAd4InvIso, mkLinIso8]
    have h1 : applyLin8 towerInvAd4TCols (applyLin8 towerInvAd4TInvCols (aesInv (applyLin8 towerInvAd4TCols x))) =
        aesInv (applyLin8 towerInvAd4TCols x) := towerInvAd4Iso.right_inv _
    rw [h1, aesInv_aesInv]
    exact towerInvAd4Iso.left_inv x
  have hbij : Bijective towerInvAd4Spec := bijective_of_involutory towerInvAd4Spec hinv
  have hddt : DiffUniform towerInvAd4Spec 4 :=
    affine_equiv_diffUniform aesInv towerInvAd4Spec towerInvAd4Iso towerInvAd4InvIso 0#8 0#8 4
      (fun x => by simp [towerInvAd4Spec]) aesInv_diffUniform_4
  have hnl : Nonlinearity towerInvAd4Spec 112 :=
    affine_equiv_nonlinearity8 aesInv towerInvAd4Spec towerInvAd4Iso towerInvAd4InvIso 0#8 0#8 112
      (fun x => by simp [towerInvAd4Spec]) aesInv_nonlinearity_112
  have hdeg : AlgDegree towerInvAd4Spec 7 :=
    algDegree_of_mobius 8 towerInvAd4Spec towerInvAd4SlicesLit towerInvAd4_slices_spec 7 rfl 0 (by decide) 254#8 rfl rfl
  exact ⟨bijective_congr (fun x => (towerInvAd4_eval_eq x).symm) hbij,
         involutory_congr (fun x => (towerInvAd4_eval_eq x).symm) hinv,
         diffUniform_congr (fun x => (towerInvAd4_eval_eq x).symm) hddt,
         nonlinearity_congr (fun x => (towerInvAd4_eval_eq x).symm) hnl,
         algDegree_congr (fun x => (towerInvAd4_eval_eq x).symm) hdeg⟩

def towerInvAd3Circuit : Circuit where
  nIn := 8
  nOut := 8
  gates := [
    ⟨.xor, 6, 7⟩,
    ⟨.xor, 2, 3⟩,
    ⟨.xor, 4, 5⟩,
    ⟨.xor, 0, 1⟩,
    ⟨.xor, 5, 7⟩,
    ⟨.xor, 1, 3⟩,
    ⟨.xor, 4, 6⟩,
    ⟨.xor, 0, 2⟩,
    ⟨.xor, 8, 10⟩,
    ⟨.xor, 9, 11⟩,
    ⟨.and, 7, 3⟩,
    ⟨.and, 6, 2⟩,
    ⟨.and, 8, 9⟩,
    ⟨.and, 5, 1⟩,
    ⟨.and, 4, 0⟩,
    ⟨.and, 10, 11⟩,
    ⟨.and, 12, 13⟩,
    ⟨.and, 14, 15⟩,
    ⟨.and, 16, 17⟩,
    ⟨.xor, 1, 5⟩,
    ⟨.xor, 20, 27⟩,
    ⟨.xor, 3, 7⟩,
    ⟨.xor, 24, 29⟩,
    ⟨.xor, 18, 21⟩,
    ⟨.xor, 23, 28⟩,
    ⟨.xor, 31, 32⟩,
    ⟨.xor, 0, 4⟩,
    ⟨.xor, 19, 22⟩,
    ⟨.xor, 34, 35⟩,
    ⟨.xor, 32, 36⟩,
    ⟨.xor, 31, 36⟩,
    ⟨.xor, 23, 25⟩,
    ⟨.xor, 22, 30⟩,
    ⟨.xor, 39, 40⟩,
    ⟨.xor, 37, 41⟩,
    ⟨.xor, 2, 6⟩,
    ⟨.xor, 21, 43⟩,
    ⟨.xor, 26, 44⟩,
    ⟨.xor, 40, 45⟩,
    ⟨.xor, 39, 45⟩,
    ⟨.xor, 38, 46⟩,
    ⟨.xor, 33, 47⟩,
    ⟨.and, 49, 47⟩,
    ⟨.and, 42, 41⟩,
    ⟨.and, 48, 46⟩,
    ⟨.and, 47, 3⟩,
    ⟨.and, 47, 7⟩,
    ⟨.and, 41, 2⟩,
    ⟨.and, 41, 6⟩,
    ⟨.and, 46, 9⟩,
    ⟨.and, 46, 8⟩,
    ⟨.and, 49, 1⟩,
    ⟨.and, 49, 5⟩,
    ⟨.and, 42, 0⟩,
    ⟨.and, 42, 4⟩,
    ⟨.and, 48, 11⟩,
    ⟨.and, 48, 10⟩,
    ⟨.and, 33, 13⟩,
    ⟨.and, 33, 12⟩,
    ⟨.and, 37, 15⟩,
    ⟨.and, 37, 14⟩,
    ⟨.and, 38, 17⟩,
    ⟨.and, 38, 16⟩,
    ⟨.xor, 66, 70⟩,
    ⟨.xor, 66, 68⟩,
    ⟨.xor, 64, 72⟩,
    ⟨.xor, 62, 73⟩,
    ⟨.xor, 60, 71⟩,
    ⟨.xor, 73, 75⟩,
    ⟨.xor, 62, 75⟩,
    ⟨.xor, 58, 72⟩,
    ⟨.xor, 56, 78⟩,
    ⟨.xor, 54, 71⟩,
    ⟨.xor, 78, 80⟩,
    ⟨.xor, 56, 80⟩,
    ⟨.xor, 57, 67⟩,
    ⟨.xor, 53, 69⟩,
    ⟨.xor, 83, 84⟩,
    ⟨.xor, 55, 65⟩,
    ⟨.xor, 83, 86⟩,
    ⟨.xor, 84, 86⟩,
    ⟨.xor, 63, 67⟩,
    ⟨.xor, 61, 65⟩,
    ⟨.xor, 89, 90⟩,
    ⟨.xor, 59, 69⟩,
    ⟨.xor, 89, 92⟩,
    ⟨.xor, 90, 92⟩,
    ⟨.xor, 37, 51⟩,
    ⟨.xor, 50, 95⟩,
    ⟨.xor, 33, 52⟩,
    ⟨.xor, 95, 97⟩,
    ⟨.xor, 50, 97⟩,
    ⟨.and, 98, 76⟩,
    ⟨.and, 99, 74⟩,
    ⟨.and, 96, 77⟩,
    ⟨.and, 98, 81⟩,
    ⟨.and, 99, 79⟩,
    ⟨.and, 96, 82⟩,
    ⟨.and, 98, 93⟩,
    ⟨.and, 99, 91⟩,
    ⟨.and, 96, 94⟩,
    ⟨.and, 98, 85⟩,
    ⟨.and, 99, 87⟩,
    ⟨.and, 96, 88⟩,
    ⟨.xor, 101, 102⟩,
    ⟨.xor, 100, 102⟩,
    ⟨.xor, 104, 105⟩,
    ⟨.xor, 103, 105⟩,
    ⟨.xor, 107, 108⟩,
    ⟨.xor, 106, 108⟩,
    ⟨.xor, 110, 111⟩,
    ⟨.xor, 109, 111⟩
  ]
  outputs := [112, 113, 114, 115, 116, 117, 118, 119]

private def towerInvAd3AdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1],
  #[1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
  #[1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  #[2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3]
]

private def towerInvAd3LdTrace : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
  #[2, 2, 1, 1, 2, 1, 1, 2, 2, 2, 3, 1, 3, 1, 3, 2],
  #[4, 5, 1, 2, 3, 5, 4, 3, 4, 5, 6, 1, 2, 4, 5, 5],
  #[6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7],
  #[7, 6, 6, 6, 6, 5, 5, 7, 7, 8, 9, 8, 9, 9, 8, 9],
  #[8, 9, 9, 7, 7, 8, 7, 8, 8, 8, 8, 9, 8, 9, 9, 8],
  #[9, 8, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  #[11, 11, 11, 11, 11, 11, 11, 11]
]

theorem towerInvAd3_metrics :
    towerInvAd3Circuit.wf = true ∧
    towerInvAd3Circuit.totalGates = 112 ∧
    towerInvAd3Circuit.countAnd = 42 ∧
    towerInvAd3Circuit.countXor = 70 ∧
    towerInvAd3Circuit.countXnor = 0 ∧
    towerInvAd3Circuit.countNot = 0 ∧
    towerInvAd3Circuit.andDepth = 3 ∧
    towerInvAd3Circuit.logicDepth = 11 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   Circuit.andDepth_eq_of_trace towerInvAd3Circuit towerInvAd3AdTrace 3 rfl rfl rfl rfl,
   Circuit.logicDepth_eq_of_trace towerInvAd3Circuit towerInvAd3LdTrace 11 rfl rfl rfl rfl⟩

private def towerInvAd3WireTrace : Array (Array (BitVec 256)) := #[
  #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#256, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc#256, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00#256, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000#256, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000#256, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256, 0xffffffffffffffffffffffffffffffff0000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000#256, 0x6666666666666666666666666666666666666666666666666666666666666666#256, 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000#256, 0x33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc#256, 0xffff0000ffffffff0000ffff00000000ffff0000ffffffff0000ffff0000#256, 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a#256],
  #[0xffffffff0000ffff00000000ffffffff00000000ffff0000ffffffff0000#256, 0x6996699669966996699669966996699669966996699669966996699669966996#256, 0xff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000#256, 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000#256, 0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000#256, 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000#256, 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000#256, 0x666666660000000066666666000000006666666600000000666666660000#256, 0x33cc33cc0000000033cc33cc33cc33cc0000000033cc33cc00000000#256, 0x5a5a00005a5a5a5a00005a5a000000005a5a00005a5a5a5a00005a5a0000#256, 0x699669960000699600000000699669960000000069960000699669960000#256, 0x33333333cccccccc33333333cccccccc33333333cccccccc33333333cccccccc#256, 0x33333333cccccccc3cc33cc3c33cc33c3cc33cc3c33cc33c33333333cccccccc#256, 0xff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00#256, 0xff00ff3333333300ff00ff33333333ccccccccff00ff00ccccccccff00ff00#256, 0x33cc33ccff00ff0033cc33ccff00ff00cccccccc00000000cccccccc00000000#256],
  #[0x33335555aaaacccc3cc35aa5a55ac33c3cc35aa5a55ac33c33335555aaaacccc#256, 0xff669955aa33cc0f0f69695a5a3c3cf00f9669a55ac33cffff9999aaaacccc#256, 0x5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa#256, 0x5a5af0f05a5af0f0aaaa0000aaaa00005a5af0f05a5af0f0aaaa0000aaaa0000#256, 0xf0f5a5a0f0f5a5affffaaaaffffaaaa0f0f5a5a0f0f5a5affffaaaaffffaaaa#256, 0x3c3c0f0fa5a59696c33cf00f5aa5699633cc00ffaa559966ccccffff55556666#256, 0x3cc36996f00fa55acc33996600ff55aac3c396960f0f5a5a33336666ffffaaaa#256, 0x3c3c66665a5a5a5a66663c3c000000003c3c66665a5a5a5a66663c3c0000#256, 0xaa5500ff99993333aa5500ff999933336666cccc55aaff006666cccc55aaff00#256, 0xaa553cc3ffff6969f00f6699a5a533336666f0f033cca55a3c3caaaa6996ff00#256, 0x966933cc5a5affff33339696ff005aa555aaf00f99993c3cf0f055553cc39966#256, 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0#256, 0xc3c3c3c30f0f0f0f3c3c3c3cf0f0f0f0c3c3c3c30f0f0f0f3c3c3c3cf0f0f0f0#256, 0xc3c3aa5566990f0f55aa3c3cf0f09966aa55c3c30f0f66993c3c55aa9966f0f0#256, 0x6996aaaaff003c3cffff3cc36969aa55cc330f0f5aa599995a5a9966cccc0ff0#256, 0xc3c3966900ff55550ff05a5acccc9966aa55ffff69693cc3666633cca55af0f0#256],
  #[0x5555c33c0f0f996633cca5a56996ffff0ff0999955aac3c36969ff003333a55a#256, 0xc33cf0f05555669900ff33339696a55a5a5a6996cc33ffff9999aa550ff03c3c#256, 0xc30090600055441100f01212848481420a50699648213cc30000224405503030#256, 0x824130c05a5a696930030690a50012214422f000118824183030000028829900#256, 0x411482280f00182433cc24816900aa550c30090950a081814848990000000550#256, 0xc3009600000055000f005a00cc009900aa00ff0069003c0066003300a500f000#256, 0xc3c3966900ff55550ff05a5acccc996600000000000000000000000000000000#256, 0xa05030c0f0f06060f0006090a0a030306060f0f030c0a0503030a0a06090f000#256, 0xaa553cc3ffff696900000000000000006666f0f033cca55a0000000000000000#256, 0x9900aa00f000c300ff00cc009600a500c300f000aa009900a5009600cc00ff0#256, 0xffff3cc36969aa55cc330f0f5aa599990000000000000000#256, 0xc00cc0c04444448800cc00008484844848484884cc00cccc888888440cc00c0c#256, 0xc33cf0f00000000000ff3333000000005a5a6996000000009999aa5500000000#256, 0x822822880a0aaaaa22228282aa000aa000aaa00a88882828a0a0000028828822#256, 0x966900005a5a000033330000ff00000055aa000099990000f0f000003cc30000#256, 0x4444422406060066224424246006666606600000442242426060660022222442#256],
  #[0xc33c0f0f00000000a5a5699600000000999955aa00000000ff0033330000#256, 0xcc2288118833cc030c21481248300c300c12482148030c33cc1188228800cc#256, 0x55aa33cc000000005a5a3c3cf00f966900000000ffff999900000000#256, 0x18180a0a000012124218500a5a0048121248005a0a50184248485a5a50504242#256, 0xf0f00009696c33c00005aa50000000000ff00009966cccc000055550000#256, 0x2882699660062112481209060096418241820096090648122112600669962882#256, 0x6996f00f0000cc330000000055aac3c3000000005a5a00006666ffff0000#256, 0x6996a5a533cccc3300005a5a699633cc966900005a5affffffffffff0000#256, 0xf0f55aaa55ac33c000000ff3c3cf00f9696000099663333999955550000#256, 0xcc335aa5a55ac33ca5a569693c3cf00f0f0f55aa99663333669966660000#256, 0x9669cc3300ffa55af00fa5a596693c3ca5a50f0fcc339966c3c366995aa50000#256, 0xc33c9966a5a533cccccc33335a5a69966996ffff00005a5a666655aaffff0000#256, 0xc33c5555ff0096960ff09696333355aa9999f0f055aac33c5555333399990000#256, 0x55559966ffff33ccffff3333a55a69963c3cffff99995a5a969655aac33c0000#256, 0xf0f55aaa55a3cc33cc3699696693c3c99995aa500ff3333999955550000#256, 0xaa5533ccaa55cc333cc33cc3699696695a5a69696969a5a53333999955550000#256],
  #[0xc3c3ffffa55a6699c3c35a5a9696f0f033cc966900005a5affffffffffff0000#256, 0xc3c3f0f0f0f0c3c3ff006699ff0066990ff00ff05aa55aa5cccc6666aaaa0000#256, 0x6996c33c5aa50ff0c3c35a5a9696f0f055aa669933ccff00ffffffffffff0000#256, 0x118800aa0f001e224de85cca536042421e780f5a00f011d24218533a5c904db2#256, 0xeb82ff966006741247125306cc96d882eb82ff966006741247125306cc96d882#256, 0xfa0aff3c6f066a300afa0fcc9ff69ac0f5faf0cc60f665c0050a003c90069530#256, 0xa09c1248e17853acf30c41d8b2e8003c506ce2b81188a35c03fcb1284218f0cc#256, 0xb11412e2ee784d8ebee41d12e188427e4e14ede21178b28e41e4e2121e88bd7e#256, 0x4b1eedde817e27beb41e12de7e7ed8bebbee1d2e718ed74e44eee22e8e8e284e#256, 0x5c5c482e06061274605c742e3a062e741428005a4e725a0028283c5a72726600#256, 0x82e400001b829966212ea3cab8483aac30a6b242a9c02b24936c11880a0a88ee#256, 0xdeb8482e1d848b124172d7e4824e14d8248eb218e7b27124bb442dd27878eeee#256, 0xe88ea9562442659a48de09068412c5ca09ca4812c50684dea99ae8426556248e#256, 0xb4d2e178224477ee28827d28be14ebbe1de248488b74dede81b2d4181724428e#256, 0x6a6aa9563fc0fcfc69f0aacc3c5aff66396cfa506cc6affa3af6f9ca6f5cac60#256, 0xbe7d3fcffffffffff33ff69fffa57bb777eef0ffbbddbd7efcfcffff7dd7ff66#256],
  #[0x7d7dafafffaabbeef3cfe48d7b21faf57dbe9969f3fc81bdfcfcddbb7887cf56#256, 0x41ebe4b15aaa2be83cc34de8335a9669fc3f9f60f5fa42bdb7b70099aaaac99c#256, 0xff96db7ea555d417cffcbb77ccffedde8bd16f9f4e27ffc34b4bff66d77d36fa#256, 0x82eb74d15aff6ff93c335ffab7de172bf66ff6f6bddb7e7eb7b722ddaffaf9ac#256, 0xc3145154a50094160ff092160033458a899160904422c3004141332291190000#256, 0x8269441100ff2558300305a096481428a42506068c131866838322990aa00000#256, 0x55558926ffaa33ccf3cf2001210068943c3c996991980018949455aa40040000#256, 0xc382d070a050c003cf002211cc0064980bd00f904a255a814848666682280000#256, 0x824130c00a554c313c031cc221961629524a6060294924243333009905500000#256, 0x6914832c5aa00be0c3c340081200f0f055aa000933cc8100fcfcddbb78870000#256, 0xb492c17820445406088039208c14e99e09c048080a24dec20102d4001724028a#256, 0x82a8400018840b10003257e0824e1408240eb210a5927024b30420d02878e8ac#256, 0x6868a9063f80b8ec61c0a08c3800fa64392c984060c481b838f4d98a68048c40#256, 0xfa02db3c250440100af80b448cf688c081d0608c402665c0010a002490041430#256, 0x800010c04a784d883c201d12a188022a4604e4e21158320e01a422100e88b92c#256, 0x491cad8e812a23aeb00e008c7a20d8b439ae1928718c810c44ecc02a08860846#256],
  #[0xd73ccd37ff551694c3cc25a1b7487cbc98199f6f1d8b187e171777334aa40000#256, 0x9641d8725aaaa7dafc3fb21721332d1eb5adf9f9d5bac318d5d56688d11d0000#256, 0xeb55b3ec50f547d1ffc05cca3396e6d907e060691a85a524cfcfdd227dd70000#256, 0xaa96535cfaf0cbe30cc36219de0094685e7a0f9979e9db81b4b4bbddfaaf0000#256, 0xeac0e9062704b3fc61f2f76cba4eee6c1d222a50c556f19c8bf0f95a407c64ec#256, 0xdcfa687e1fc4ecea694099acb41413fa30ecd0486ae05f7a39f60d8a7f208eca#256, 0xc91cbd4ecb526e268c2e1d9edba8da9e7faafdca60d4b3024548e23a060eb16a#256, 0xb31e76b2a42e63bebaf60bc8f6d65074b87e79a431aae4cc45e6c00e98821c76#256]
]

private def towerInvAd3TCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x21#8 | ⟨1, _⟩ => 0xd6#8 | ⟨2, _⟩ => 0x97#8 | ⟨3, _⟩ => 0x9f#8 | ⟨4, _⟩ => 0x90#8 | ⟨5, _⟩ => 0x86#8 | ⟨6, _⟩ => 0x9a#8 | ⟨7, _⟩ => 0x72#8
private def towerInvAd3TInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0xff#8 | ⟨1, _⟩ => 0x5c#8 | ⟨2, _⟩ => 0xb7#8 | ⟨3, _⟩ => 0x0c#8 | ⟨4, _⟩ => 0xdb#8 | ⟨5, _⟩ => 0xfe#8 | ⟨6, _⟩ => 0xf9#8 | ⟨7, _⟩ => 0xcb#8
private def towerInvAd3Iso : LinIso 8 := mkLinIso8 towerInvAd3TCols towerInvAd3TInvCols rfl rfl
private def towerInvAd3InvIso : LinIso 8 := mkLinIso8 towerInvAd3TInvCols towerInvAd3TCols rfl rfl
private def towerInvAd3Spec (x : BitVec 8) : BitVec 8 := towerInvAd3InvIso.fn (aesInv (towerInvAd3Iso.fn x))
private def towerInvAd3SlicesLit : List (BitVec 256) := [0xd73ccd37ff551694c3cc25a1b7487cbc98199f6f1d8b187e171777334aa40000#256, 0x9641d8725aaaa7dafc3fb21721332d1eb5adf9f9d5bac318d5d56688d11d0000#256, 0xeb55b3ec50f547d1ffc05cca3396e6d907e060691a85a524cfcfdd227dd70000#256, 0xaa96535cfaf0cbe30cc36219de0094685e7a0f9979e9db81b4b4bbddfaaf0000#256, 0xeac0e9062704b3fc61f2f76cba4eee6c1d222a50c556f19c8bf0f95a407c64ec#256, 0xdcfa687e1fc4ecea694099acb41413fa30ecd0486ae05f7a39f60d8a7f208eca#256, 0xc91cbd4ecb526e268c2e1d9edba8da9e7faafdca60d4b3024548e23a060eb16a#256, 0xb31e76b2a42e63bebaf60bc8f6d65074b87e79a431aae4cc45e6c00e98821c76#256]

private theorem towerInvAd3_slices_spec : towerInvAd3SlicesLit = Circuit.funcToSlices 8 towerInvAd3Spec := rfl

theorem towerInvAd3_eval_eq : ∀ x : BitVec 8, towerInvAd3Circuit.evalBitVec 8 x = towerInvAd3Spec x :=
  Circuit.evalBitVec_eq_of_sliceTrace towerInvAd3Circuit 8 towerInvAd3Spec towerInvAd3WireTrace towerInvAd3SlicesLit
    rfl rfl rfl rfl rfl towerInvAd3_slices_spec

theorem towerInvAd3_crypto :
    Bijective (towerInvAd3Circuit.evalBitVec 8) ∧
    Involutory (towerInvAd3Circuit.evalBitVec 8) ∧
    DiffUniform (towerInvAd3Circuit.evalBitVec 8) 4 ∧
    Nonlinearity (towerInvAd3Circuit.evalBitVec 8) 112 ∧
    AlgDegree (towerInvAd3Circuit.evalBitVec 8) 7 := by
  have hinv : Involutory towerInvAd3Spec := fun x => by
    simp only [towerInvAd3Spec, towerInvAd3Iso, towerInvAd3InvIso, mkLinIso8]
    have h1 : applyLin8 towerInvAd3TCols (applyLin8 towerInvAd3TInvCols (aesInv (applyLin8 towerInvAd3TCols x))) =
        aesInv (applyLin8 towerInvAd3TCols x) := towerInvAd3Iso.right_inv _
    rw [h1, aesInv_aesInv]
    exact towerInvAd3Iso.left_inv x
  have hbij : Bijective towerInvAd3Spec := bijective_of_involutory towerInvAd3Spec hinv
  have hddt : DiffUniform towerInvAd3Spec 4 :=
    affine_equiv_diffUniform aesInv towerInvAd3Spec towerInvAd3Iso towerInvAd3InvIso 0#8 0#8 4
      (fun x => by simp [towerInvAd3Spec]) aesInv_diffUniform_4
  have hnl : Nonlinearity towerInvAd3Spec 112 :=
    affine_equiv_nonlinearity8 aesInv towerInvAd3Spec towerInvAd3Iso towerInvAd3InvIso 0#8 0#8 112
      (fun x => by simp [towerInvAd3Spec]) aesInv_nonlinearity_112
  have hdeg : AlgDegree towerInvAd3Spec 7 :=
    algDegree_of_mobius 8 towerInvAd3Spec towerInvAd3SlicesLit towerInvAd3_slices_spec 7 rfl 0 (by decide) 254#8 rfl rfl
  exact ⟨bijective_congr (fun x => (towerInvAd3_eval_eq x).symm) hbij,
         involutory_congr (fun x => (towerInvAd3_eval_eq x).symm) hinv,
         diffUniform_congr (fun x => (towerInvAd3_eval_eq x).symm) hddt,
         nonlinearity_congr (fun x => (towerInvAd3_eval_eq x).symm) hnl,
         algDegree_congr (fun x => (towerInvAd3_eval_eq x).symm) hdeg⟩

end SboxAES108

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem ca94efde2bd14b8cd : Universal (edge c2d0468e1ee0af5cf) 17 :=
  combine_pieces c2d0468e1ee0af5cf c7f26bb9220e70106 c09b8f4b189ded1d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @cb01b91e78fa7557b) (by decide) (by decide)

def c7e933df8f9326ac8 : Rule (edge cc531cd430a192b5d) :=
  labelled_rule cc531cd430a192b5d c506505ea77394bb5 ccf730f251a41056c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c63c9832acf3813f3) (by decide) (by decide)

theorem cbd4eb5e3bb324054 : Universal (edge c94a32a1f616cabde) 17 :=
  by_window ([c0721e4f09eae4dd4, c2e3eb47a3e2a425d, ca477c2324231ac28] : List (Rule (edge c94a32a1f616cabde))).get 17 0 8 (by decide) (by decide)

theorem cce5595a354655db6 : Universal (edge c451f84c58a25ed1e) 18 :=
  combine_pieces c451f84c58a25ed1e c7517c4eb6b9365ab c09b8f4b189ded1d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @cb01b91e78fa7557b) (by decide) (by decide)

theorem c37a57e0b4fdd7bac : Universal (edge c5f81bba22ab4a871) 15 :=
  by_window ([c59478bcb69b31612, cea31e0601473d0a8] : List (Rule (edge c5f81bba22ab4a871))).get 15 5 0 (by decide) (by decide)

theorem c8ef58886dd58f2ce : Universal (edge ccc19e248fea836b0) 19 :=
  combine_pieces ccc19e248fea836b0 c69d8d0d152c89ee5 c09b8f4b189ded1d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @cc9f72d394a53c4be) (by exact @cb01b91e78fa7557b) (by decide) (by decide)

theorem c15e9b8f8a8cc93c9 : Universal (edge c152534c1ae17280f) 17 :=
  by_window ([ca4d10b516caeb207, c35008061e9c0c1cf] : List (Rule (edge c152534c1ae17280f))).get 17 6 0 (by decide) (by decide)

theorem c59ccfd493d4aeba2 : Universal (edge cfb9a7dac83d1f65e) 17 :=
  combine_pieces cfb9a7dac83d1f65e caa9b670edd814cb1 c78491d759f146f2c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 1, .inl 2, .inl 3, .inr 11]).get
    6 13 (by exact @c834a1ebfbea65086) (by exact @cb9595ec9cdce13ad) (by decide) (by decide)

def c0f60e400f3610c10 : Rule (edge ce25d0ef2063939c2) :=
  labelled_rule ce25d0ef2063939c2 cba24dfebe20b1c3e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c42345de388437d55) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9e600e67647e0779 : Rule (edge c2a170f378c25928b) :=
  labelled_rule c2a170f378c25928b c318e866e782d32cc c9e92f104b09999a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c9f1c7b23e3c54f8b) (by decide) (by decide)

theorem cfbf6a6b495314d56 : Universal (edge c8f5adcb3d66f1fd7) 19 :=
  ScoreSeed.by_scores ([cc6eaf8bb01ee164c, c9b847769624d0ec8, cb7155efedb0e1e53] : List (Rule (edge c8f5adcb3d66f1fd7))).get 19 7 10 (by decide) (PortOrder.turn_middle (D:=edge c8f5adcb3d66f1fd7) (E:=edge ce0fe16b22eae0f39) (by decide) c3d2db30cbd1a3db8 (by decide))

theorem ce2c6b9500b55d636 : Universal (edge c37e4b8b24a1dd968) 18 :=
  combine_pieces c37e4b8b24a1dd968 ca282e1e1c9e3dbd2 c09b8f4b189ded1d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @cb01b91e78fa7557b) (by decide) (by decide)

def cb80e3171196a3967 : Rule (edge c824cf30cbddc456e) :=
  labelled_rule c824cf30cbddc456e ccd8d232bded64644 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cea7956c6b3d020bf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0a18a0d018e730d1 : Universal (edge ca048244b7ba14aaf) 11 :=
  combine_pieces ca048244b7ba14aaf c88dd149036209be0 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @c2877cc28b07ebea3) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c746bb6b312ab5ba6 : Universal (edge c37358ff1a3c5152d) 9 :=
  combine_pieces c37358ff1a3c5152d cc865e2e7424f72ed c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @c3ff1286aaa39eb67) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5fdbb2fe55005933 : Universal (edge c28c175c971cf7529) 14 :=
  combine_pieces c28c175c971cf7529 ca7e3d063d2a13046 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    14 2 (by exact @c0a10b82c6015a7db) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c06e3ded91fac01ac : Universal (edge cebf50709b8bfecf7) 19 :=
  combine_pieces cebf50709b8bfecf7 cef89b38643d5f28f c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    19 1 (by exact @c6b60042b498e2efb) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c80b30104c79e791c : Universal (edge c77c92310b272d000) 19 :=
  combine_pieces c77c92310b272d000 c7ee418bb889beef0 c09b8f4b189ded1d6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @cb01b91e78fa7557b) (by decide) (by decide)

def c929d6b17f4e56510 : Rule (edge c5a82fd754ddec8d5) :=
  labelled_rule c5a82fd754ddec8d5 c23c160a343dda29e c9e92f104b09999a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c9f1c7b23e3c54f8b) (by decide) (by decide)

theorem c2b7c0232e4337a2b : Universal (edge c083a6ef82af866bf) 17 :=
  by_window ([c7ff674e8549abbb0, c94185429caf74711] : List (Rule (edge c083a6ef82af866bf))).get 17 5 0 (by decide) (by decide)

def c5f56a042e3570f69 : Rule (edge c774c90de92867b5e) :=
  labelled_rule c774c90de92867b5e c2db4f97835cacbce c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c72c699b0fee9b44d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd4955ff26fd7b382 : Rule (edge cfacdfc3be5732524) :=
  labelled_rule cfacdfc3be5732524 c80d121e35a26bff1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c7ff90fa14c529825) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce929ca587b06c441 : Rule (edge c670de6d0b172736e) :=
  labelled_rule c670de6d0b172736e c786ab7c3988270d9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c12d44f60b7a0e3c4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem caf3c2f7d500c7960 : Universal (edge cd50f6dae879f4de5) 12 :=
  combine_pieces cd50f6dae879f4de5 cd6549060a0192647 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    12 2 (by exact @ca31f54ecd36a256c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

noncomputable def c53cea1c0edb98092 : PortOrder.Rule (edge c40ac6f76d7b5c814) :=
  PortOrder.labelled c40ac6f76d7b5c814 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c40ac6f76d7b5c814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2fa6cf83fab6affd : PortOrder.Rule (edge c40ac6f76d7b5c814) :=
  PortOrder.labelled c40ac6f76d7b5c814 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cb01b91e78fa7557b) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c40ac6f76d7b5c814.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c09b8f4b189ded1d6 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb6e58ab1ad59058f : Universal (edge cada350c8dbb1b0d3) 26 := by
  intro V _ R law room; exact single c14991d4ccc4af91a R law (by change 26≤_; omega)

def c1430bb53b1a92037 : Rule (edge c0b3775ac9a0867e2) :=
  labelled_rule c0b3775ac9a0867e2 c506505ea77394bb5 c67b4b9c3e68a4fdc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c71765dfbe07e47d8) (by decide) (by decide)

theorem ca6a7f4c781953203 : Universal (edge c137c3d1defa85124) 19 :=
  LeafCertificates.relabel c137c3d1defa85124 c83ff3929a3dc0067 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c6b6d77a3a7fa65e5) (by decide)

def c0bf8ffef70bb1a15 : Rule (edge ce2a9b67fe38c8d31) :=
  labelled_rule ce2a9b67fe38c8d31 ce77aeefb9ab54344 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 3 (by exact @ced3c662d49a424ee) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c08e29f091a613355 : Universal (edge cbf76e667269d76fc) 15 :=
  LeafCertificates.relabel cbf76e667269d76fc c2d130bf4ea88cfed ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c6d32b1fbc2ceed17) (by decide)

theorem ce6388f3d197d8f90 : Universal (edge c226398e8e5367626) 19 :=
  combine_pieces c226398e8e5367626 cd44f966a45cc99ab c35b62040b618451f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @ceb311bbe4db571c9) (by exact @c728067bb6466549c) (by decide) (by decide)

theorem c3616af7c597ae935 : Universal (edge c093a7faa799465fb) 20 :=
  combine_pieces c093a7faa799465fb cd44f966a45cc99ab c67db83ab12d4dda0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @ceb311bbe4db571c9) (by exact @c215ccac60e79b58f) (by decide) (by decide)

theorem c5332f1af97a4cd8d : Universal (edge c78b17c231252a4ca) 19 :=
  LeafCertificates.relabel c78b17c231252a4ca cf69b0f820ea9885f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cbf048e329767f28e) (by decide)

theorem c2f9bd664a88e0f6e : Universal (edge ca215b1737f4acf0f) 19 :=
  combine_pieces ca215b1737f4acf0f cd44f966a45cc99ab c9509deaf599ca7f8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @ceb311bbe4db571c9) (by exact @c25a943fa6c8b0db9) (by decide) (by decide)

theorem cbcc09f13c332b67b : Universal (edge cf2af0047e197f9e1) 24 :=
  ScoreSeed.by_scores ([c0e4fa2c83c3cb26e, c1e17081b942fce76] : List (Rule (edge cf2af0047e197f9e1))).get 24 11 15 (by decide) c8ac9ca680e78c2b6

theorem cb7c7a37120def016 : Universal (edge c67341e5c09c303db) 26 := by
  intro V _ R law room; exact single c9d3b3094458d34bb R law (by change 26≤_; omega)

theorem cc5b8fdb5746fcbab : Universal (edge ca27722adf5c73275) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca27722adf5c73275))).get ([cdea82650f5afa57a] : List (PortOrder.Rule (edge ca27722adf5c73275))).get 28 14 (by decide) (by decide) (by decide)

theorem c62b989dd49271f33 : Universal (edge cfb89cb43dfd30dad) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfb89cb43dfd30dad))).get ([ccd84d949b6152955] : List (PortOrder.Rule (edge cfb89cb43dfd30dad))).get 30 15 (by decide) (by decide) (by decide)

theorem cd7d86b12d1b882f3 : Universal (edge cf248acf7dec1443b) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf248acf7dec1443b))).get ([c8a54ec6e1bf9bd89] : List (PortOrder.Rule (edge cf248acf7dec1443b))).get 32 16 (by decide) (by decide) (by decide)

theorem c4908ba7aadf52dde : Universal (edge c0e152eb4881c65e1) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0e152eb4881c65e1))).get ([c5a9f5d6e3411de8c] : List (PortOrder.Rule (edge c0e152eb4881c65e1))).get 34 17 (by decide) (by decide) (by decide)

theorem c474776df8ab5c6cd : Universal (edge cf0e2b1895dce59e5) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf0e2b1895dce59e5))).get ([c0f059da6600c80b6] : List (PortOrder.Rule (edge cf0e2b1895dce59e5))).get 36 18 (by decide) (by decide) (by decide)

theorem c6541efe334cc6a22 : Universal (edge cb8a25e66a83ae74d) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb8a25e66a83ae74d))).get ([cb12cbf1e9b8e4593] : List (PortOrder.Rule (edge cb8a25e66a83ae74d))).get 38 19 (by decide) (by decide) (by decide)

theorem c1b6417866bdafbb0 : Universal (edge c2d1b0208823301b3) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2d1b0208823301b3))).get ([cc8388795e1b4d84f] : List (PortOrder.Rule (edge c2d1b0208823301b3))).get 40 20 (by decide) (by decide) (by decide)

theorem c7f594cd793129433 : Universal (edge cf54ec7a8428eb334) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf54ec7a8428eb334))).get ([c443d8fea375b9698] : List (PortOrder.Rule (edge cf54ec7a8428eb334))).get 42 21 (by decide) (by decide) (by decide)

noncomputable def cdeb504fd15f76977 : PortOrder.Rule (edge c9a2f05b087a0f332) :=
  PortOrder.labelled c9a2f05b087a0f332 (PortOrder.four 0 11 0 3) (PortOrder.four 0 13 0 3) (PortOrder.four 0 13 0 14)
    (PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c506505ea77394bb5 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 ca956919c07c026e3 c506505ea77394bb5 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @cecc4e319c7c30ec2) (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f))
    c1e6e80b498492650 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a2f05b087a0f332.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c506505ea77394bb5 c333a878e83ea8d96) p)) (c1e6e80b498492650 e.1) (c1e6e80b498492650 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c63bfeff927b66930 : Universal (edge c231eb590c84a362b) 31 :=
  ScoreSeed.by_scores ([c334bc994054c11a1, cab52789948352617] : List (Rule (edge c231eb590c84a362b))).get 31 11 17 (by decide) c3caacbe082392d84

def c66aef29731672475 : Rule (edge c8fe1cb693f1cb9f1) :=
  labelled_rule c8fe1cb693f1cb9f1 c506505ea77394bb5 c4db9de1c1568aed5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cc80954b4c6b1871e) (by decide) (by decide)

theorem ca1adb24dde720514 : Universal (edge c9b5de295c85d3b2b) 21 :=
  combine_pieces c9b5de295c85d3b2b c5c6a01b68ef7f63f c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @cb192a34b6bfb6bb2) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def cb6fc2edcefac4894 : Rule (edge c7cf82ecde0975313) :=
  labelled_rule c7cf82ecde0975313 c506505ea77394bb5 cb2efff7ad78bd079 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd645a05291f71174) (by decide) (by decide)

def cb70e4776aafba409 : Rule (edge c0e9b2fec2a2f1403) :=
  labelled_rule c0e9b2fec2a2f1403 c3378912abcd0c9eb c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c5846932ee2e8e41c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc2f4dbc69d033e5c : Universal (edge c65e432f5b27e89d3) 21 :=
  combine_pieces c65e432f5b27e89d3 c7fad7dbefe3c57fe ca956919c07c026e3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @cecc4e319c7c30ec2) (by decide) (by decide)

theorem c41a2f4dd8e56ce96 : Universal (edge c1af6b6894d859906) 22 :=
  by_window ([c4ebd9cde4703c0f2, c80a620451cb41e72] : List (Rule (edge c1af6b6894d859906))).get 22 0 7 (by decide) (by decide)

theorem ca586669fc9d7a38a : Universal (edge c6b1bdd0f748a0ec5) 22 :=
  LeafCertificates.relabel c6b1bdd0f748a0ec5 c339d8496bcfa9d55 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cfb899334b60b2eaa) (by decide)

theorem c37ac6176c13912e5 : Universal (edge ce789572aa61c550a) 22 :=
  combine_pieces ce789572aa61c550a c2173d6f991883e70 ca956919c07c026e3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c7296313d02fa6288) (by exact @cecc4e319c7c30ec2) (by decide) (by decide)

theorem cdc9c453805c103f2 : Universal (edge c6f1bb928ec8a7835) 24 :=
  by_window ([c10a197bebfa06db6, c91afb7d9cd741c08] : List (Rule (edge c6f1bb928ec8a7835))).get 24 0 8 (by decide) (by decide)

theorem c4c5820b0d25fc102 : Universal (edge c3ec71ecbd64e4b4e) 23 :=
  combine_pieces c3ec71ecbd64e4b4e c3e2bf66ed6b41059 ca956919c07c026e3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 13 (by exact @ce785ef0f05a6bdac) (by exact @cecc4e319c7c30ec2) (by decide) (by decide)

theorem cf34847fea0ae64ef : Universal (edge c3cb0f03747ddd622) 18 :=
  combine_pieces c3cb0f03747ddd622 c3e2bf66ed6b41059 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @ce785ef0f05a6bdac) (by exact @c066a270a282d42d0) (by decide) (by decide)

noncomputable def c9400f982e7b9bc09 : PortOrder.Rule (edge cc57efa02fdb0d43f) :=
  PortOrder.labelled cc57efa02fdb0d43f (PortOrder.four 0 11 1 3) (PortOrder.four 0 13 1 3) (PortOrder.four 0 13 12 15)
    (PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c4781a4657d72e7b6 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 ca956919c07c026e3 c4781a4657d72e7b6 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @cecc4e319c7c30ec2) (by exact @cd06fbaed28e3fe49) (by exact @c23283b870e88006f))
    cc6563f1840ce6935 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc57efa02fdb0d43f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c4781a4657d72e7b6 c333a878e83ea8d96) p)) (cc6563f1840ce6935 e.1) (cc6563f1840ce6935 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3266f382f1f8d26b : Universal (edge c643c9b61c9043a2c) 21 :=
  combine_pieces c643c9b61c9043a2c cdf14b4165043bd9d c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @c3b805c14293a51dd) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem cae0ab5ac5d0660ca : Universal (edge c58e50df9ff0f0267) 20 :=
  combine_pieces c58e50df9ff0f0267 cd44f966a45cc99ab c4535f67359c712d3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @ceb311bbe4db571c9) (by exact @cc0975b02d4ea292a) (by decide) (by decide)

theorem ce23b89973b12c464 : Universal (edge c86536681be136e83) 18 :=
  by_window ([c8ad823e873abe9a0, c937f934d76a58747] : List (Rule (edge c86536681be136e83))).get 18 8 0 (by decide) (by decide)

theorem cee8214416e1dd696 : Universal (edge c5c8580fe16846e81) 21 :=
  combine_pieces c5c8580fe16846e81 cd44f966a45cc99ab cc5676bbe70c05cb8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @ceb311bbe4db571c9) (by exact @c4de9d471bab77f2f) (by decide) (by decide)

theorem c299df99845e0f053 : Universal (edge c955f8152a3acb1bb) 15 :=
  combine_pieces c955f8152a3acb1bb c0fe28246241df624 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 3 (by exact @ccf5d0236a83f1637) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c49039ac3cd01a810 : Universal (edge c45878e41f39967e3) 15 :=
  LeafCertificates.relabel c45878e41f39967e3 c950e2680d78b690a ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c36c912e33654c194) (by decide)

theorem ced848a93a0f1b78c : Universal (edge c6a59c175ceb04d72) 18 :=
  ScoreSeed.by_scores ([c34a343c6d3cbc9c2, c60ab85b21cf24c0d, c0fce5cf57e151f3b] : List (Rule (edge c6a59c175ceb04d72))).get 18 8 11 (by decide) (PortOrder.turn_middle (D:=edge c6a59c175ceb04d72) (E:=edge c5bf7a85470e7dae2) (by decide) cd7815528c16dad4d (by decide))

theorem c8d6bdb41bb1cba03 : Universal (edge c13151334f98b1fe8) 16 :=
  by_window ([c2685a9d6e3bd08df, c01525eab60d4321f] : List (Rule (edge c13151334f98b1fe8))).get 16 8 0 (by decide) (by decide)

theorem c467ecf2b4bc8ac12 : Universal (edge cdcc89cca5731722e) 19 :=
  ScoreSeed.by_scores ([c71eb4ea9c1dce07d, cd2cbc6d2ca8efd9f, c517410b66c3d6413] : List (Rule (edge cdcc89cca5731722e))).get 19 9 12 (by decide) (PortOrder.turn_middle (D:=edge cdcc89cca5731722e) (E:=edge cdd8a6c2b4bc49320) (by decide) c57016810f77ba082 (by decide))

theorem cbe823771c9c188f3 : Universal (edge cfbcde392ea6227e4) 17 :=
  by_window ([c9bd2dc2da80d4aa6, cb6b60c8511cc3830] : List (Rule (edge cfbcde392ea6227e4))).get 17 8 0 (by decide) (by decide)

theorem cc4f96e535a102899 : Universal (edge cfc48c259340e540d) 21 :=
  combine_pieces cfc48c259340e540d cd44f966a45cc99ab cf482401a42406b39 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @ceb311bbe4db571c9) (by exact @c786ead8c52574a78) (by decide) (by decide)

theorem cdadaac57e7ad8f9d : Universal (edge c83eacbf8fa8b601e) 15 :=
  combine_pieces c83eacbf8fa8b601e c563b7edbeec68fe2 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 3 (by exact @c11b5826010ceabb2) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5e72e65e60adf5a5 : Rule (edge ce94d505594324843) :=
  labelled_rule ce94d505594324843 c38395abd072b8384 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c55e69f81ffa8cadb) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c74af1c0edf3a38ff : PortOrder.Rule (edge c324e2670c01ddf5c) :=
  PortOrder.labelled c324e2670c01ddf5c (PortOrder.four 0 11 3 3) (PortOrder.four 0 13 3 3) (PortOrder.four 0 16 17 3)
    (PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @cecc4e319c7c30ec2) (by exact @c23283b870e88006f) (by exact @c23283b870e88006f))
    cbe7a74cca3b7305a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c324e2670c01ddf5c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96) p)) (cbe7a74cca3b7305a e.1) (cbe7a74cca3b7305a e.2)))=true by decide) e he))
    [(false,false), (true,true), (false,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca8664271adfa2337 : PortOrder.Rule (edge c324e2670c01ddf5c) :=
  PortOrder.labelled c324e2670c01ddf5c (PortOrder.four 0 11 3 3) (PortOrder.four 0 13 3 3) (PortOrder.four 0 13 14 17)
    (PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96) (PortOrder.four_bounds c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96 (by exact @c7227043c9b76d235) (by exact @cecc4e319c7c30ec2) (by exact @c23283b870e88006f) (by exact @c23283b870e88006f))
    cbe7a74cca3b7305a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c324e2670c01ddf5c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca956919c07c026e3 c333a878e83ea8d96 c333a878e83ea8d96) p)) (cbe7a74cca3b7305a e.1) (cbe7a74cca3b7305a e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c60b2a683e6ca44d2 : Universal (edge c35741875202b3598) 21 :=
  ScoreSeed.by_scores ([cd4a338ceed6fe333, cbe6b8d56da68f41c] : List (Rule (edge c35741875202b3598))).get 21 8 11 (by decide) c16a972b2f30451d7

theorem ce528f87d80322b50 : Universal (edge ce668605b8624bedd) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce668605b8624bedd))).get ([c48a4a12e6e60104e] : List (PortOrder.Rule (edge ce668605b8624bedd))).get 24 12 (by decide) (by decide) (by decide)

theorem cfaee31fc9422acbf : Universal (edge cb66478ac95ca7196) 26 := by
  intro V _ R law room; exact single c0c79f55e26bdf377 R law (by change 26≤_; omega)

theorem c4c9427d21fe5ccfc : Universal (edge cb837fb432a14bcc3) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb837fb432a14bcc3))).get ([c23b3781ee1b4cd40] : List (PortOrder.Rule (edge cb837fb432a14bcc3))).get 28 14 (by decide) (by decide) (by decide)

theorem cdb04df29df48b877 : Universal (edge c4cb8f9cd28ed5788) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4cb8f9cd28ed5788))).get ([c8f12c4bccb69ca56] : List (PortOrder.Rule (edge c4cb8f9cd28ed5788))).get 30 15 (by decide) (by decide) (by decide)

theorem c84df80b318e76c83 : Universal (edge cf81291807480fed2) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf81291807480fed2))).get ([cee7d2c120788b7b8] : List (PortOrder.Rule (edge cf81291807480fed2))).get 32 16 (by decide) (by decide) (by decide)

theorem c0b11ee23abbd4d49 : Universal (edge cde3666eaa5470aad) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cde3666eaa5470aad))).get ([c62eeafa48336d83d] : List (PortOrder.Rule (edge cde3666eaa5470aad))).get 34 17 (by decide) (by decide) (by decide)

theorem c231d7724de3aba0c : Universal (edge cf38973347c0dcee9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf38973347c0dcee9))).get ([c5d5ace0de9b2ae55] : List (PortOrder.Rule (edge cf38973347c0dcee9))).get 36 18 (by decide) (by decide) (by decide)

theorem c0518e3f9c6d20012 : Universal (edge c0a85c85874555288) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0a85c85874555288))).get ([c67e551e5ce60d8e2] : List (PortOrder.Rule (edge c0a85c85874555288))).get 38 19 (by decide) (by decide) (by decide)

theorem ca5f3ca3c5984ca3c : Universal (edge cc0d8a1ac9799b0dc) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc0d8a1ac9799b0dc))).get ([cea461f869fa2214b] : List (PortOrder.Rule (edge cc0d8a1ac9799b0dc))).get 40 20 (by decide) (by decide) (by decide)

theorem c51ad48adb70fa2ed : Universal (edge ced6d5771dba5c9ca) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge ced6d5771dba5c9ca))).get ([c02f910f8def13c1d, c49a145a54dca8531] : List (PortOrder.Rule (edge ced6d5771dba5c9ca))).get 29 14 (by decide) (by decide) (by decide)

def cdac9743e0eb53df5 : Rule (edge ce958035e5d86f5ac) :=
  labelled_rule ce958035e5d86f5ac c4781a4657d72e7b6 cc58de0914ed93311 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c475b80a16c7bcd55) (by decide) (by decide)

theorem c8bdb4db376abbcc8 : Universal (edge c332d6b7fb97ef923) 22 :=
  ScoreSeed.by_scores ([cb2f84870d1a51c5a, c89e86496be25bf5d, ce116f839ca1549ce] : List (Rule (edge c332d6b7fb97ef923))).get 22 8 11 (by decide) c38d7d9a93f15020c

theorem c9fbaf60c2a42ac20 : Universal (edge cc25be80fed7c130a) 19 :=
  combine_pieces cc25be80fed7c130a c24fcced8f2a8fb0e c05810d4c6cb6aab5 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    11 12 (by exact @c0b033d90cc63bfc9) (by exact @cd60cfb390d61a134) (by decide) (by decide)

theorem c3b21f4f778a586b0 : Universal (edge cd81b5174337b8d6a) 16 :=
  LeafCertificates.relabel cd81b5174337b8d6a c5c6a01b68ef7f63f ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @cb192a34b6bfb6bb2) (by decide)

theorem c40fcf92103f42c14 : Universal (edge c9fc2d65054e422c2) 15 :=
  combine_pieces c9fc2d65054e422c2 ce57c9a5faa334fd4 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @c6e373fb07e610a11) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3a928b7a03c2a02a : Rule (edge ce70e1cc42e586717) :=
  labelled_rule ce70e1cc42e586717 ca297e5dfde1788c2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @ce3e26ed3298e914c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ceaf900914f1e9509 : Rule (edge ce0e10d5e90924ace) :=
  labelled_rule ce0e10d5e90924ace c0da54b95d34ef793 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c108913f75612c483) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc95cee23707ec548 : Universal (edge ca37c15cde96c4db8) 19 :=
  by_window ([c236d2cc547bfb8ae, c00e209deefd48eb1] : List (Rule (edge ca37c15cde96c4db8))).get 19 7 0 (by decide) (by decide)

theorem c82f788a3888f3784 : Universal (edge c94f67ea80fdb0922) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c94f67ea80fdb0922))).get ([c896c3243e9f10c0f, c09ba6fd074c84408] : List (PortOrder.Rule (edge c94f67ea80fdb0922))).get 31 15 (by decide) (by decide) (by decide)

def c35ea6722991d602f : Rule (edge cc2d0c5c074e9a1fa) :=
  labelled_rule cc2d0c5c074e9a1fa c634c32c6ec97a93e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c057eebbf7394e85d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce10812a6264598da : Universal (edge c7e0006af086a801f) 16 :=
  LeafCertificates.relabel c7e0006af086a801f cdf14b4165043bd9d ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @c3b805c14293a51dd) (by decide)

theorem c047de0d3c0a23a31 : Universal (edge c5d3139418dd74f85) 14 :=
  combine_pieces c5d3139418dd74f85 c5ce5dc951087cc8d c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @c64bf49156feba7f8) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c0b488238a08106d3 : Universal (edge c7f4fb879207c6c0d) 13 :=
  LeafCertificates.relabel c7f4fb879207c6c0d c82cacb787819a799 ([0, 1, 2, 4, 5, 6, 8, 3, 7]).get false (by decide) (by decide) (by exact @c7895fb0bc624bf6e) (by decide)

theorem c6204b0b61ae93284 : Universal (edge cf36f18f74a2435c9) 20 :=
  combine_pieces cf36f18f74a2435c9 c24fcced8f2a8fb0e c5ca3a1169b97a03a ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    11 13 (by exact @c0b033d90cc63bfc9) (by exact @cda2c51d3fb1e96d5) (by decide) (by decide)

def c8c22746f211fe647 : Rule (edge c48950417bd94af79) :=
  labelled_rule c48950417bd94af79 c30a5418987438abe c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @c892db76323003e3a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce8302b79428f7561 : Universal (edge cc6c244d77baa9118) 16 :=
  by_window ([c0fdc23f931e0084d, c49481197ab4b38b0] : List (Rule (edge cc6c244d77baa9118))).get 16 5 0 (by decide) (by decide)

def c8f6b572c8f63f8aa : Rule (edge cefa9fcded9484e30) :=
  labelled_rule cefa9fcded9484e30 c4baa4b68083c1465 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c54f162d5393215dc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd72cbd08216746e5 : Universal (edge cc30a472019852026) 15 :=
  LeafCertificates.relabel cc30a472019852026 c0fe28246241df624 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @ccf5d0236a83f1637) (by decide)

def c562c69fb3d62fe23 : Rule (edge c07670688523ca919) :=
  labelled_rule c07670688523ca919 c4781a4657d72e7b6 cf2c3a647995678a4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c7f21c9eab3d1a327) (by decide) (by decide)

theorem cf936d076de9ddb03 : Universal (edge c415624a2e3455dee) 16 :=
  combine_pieces c415624a2e3455dee cabf5f69803cdc681 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @ce73b509c098b9d31) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c56c01b622d8b6879 : Universal (edge c8d0f2ac01a05a232) 20 :=
  ScoreSeed.by_scores ([c6825b09bdd7e30a4, c97686a5bec7a7376] : List (Rule (edge c8d0f2ac01a05a232))).get 20 7 10 (by decide) c5b275e1dd2386f1b

def c944af4a41d7f2b08 : Rule (edge c63ab3e7fed651959) :=
  labelled_rule c63ab3e7fed651959 c4781a4657d72e7b6 c9e92f104b09999a6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @c9f1c7b23e3c54f8b) (by decide) (by decide)

theorem c0ae0c2d301477ecd : Universal (edge cdb917deb69229598) 26 := by
  intro V _ R law room; exact single cb8bf39584486ed15 R law (by change 26≤_; omega)

theorem cf2b300a221f77ef2 : Universal (edge c80f49eafcc8b29b1) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c80f49eafcc8b29b1))).get ([c30869221ba9a0e0e] : List (PortOrder.Rule (edge c80f49eafcc8b29b1))).get 28 14 (by decide) (by decide) (by decide)

theorem cec4ef0eb71b47c65 : Universal (edge ce36b3b0556071bbb) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce36b3b0556071bbb))).get ([c998133e3e8335de6] : List (PortOrder.Rule (edge ce36b3b0556071bbb))).get 32 16 (by decide) (by decide) (by decide)

theorem c849725d8a108505a : Universal (edge c13d46e5f946c4bdb) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c13d46e5f946c4bdb))).get ([ce270d6a11be0395f] : List (PortOrder.Rule (edge c13d46e5f946c4bdb))).get 34 17 (by decide) (by decide) (by decide)

theorem cde8fa63e7231cc23 : Universal (edge c68e967159f1c535c) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c68e967159f1c535c))).get ([c1b7923a5e148c994] : List (PortOrder.Rule (edge c68e967159f1c535c))).get 36 18 (by decide) (by decide) (by decide)

theorem cd6e26b16243b1bac : Universal (edge c41efd8cf1c7f4509) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c41efd8cf1c7f4509))).get ([cbef4285777822fcd] : List (PortOrder.Rule (edge c41efd8cf1c7f4509))).get 38 19 (by decide) (by decide) (by decide)

def ca9e583c7091e24bc : Rule (edge c4bf5d5bfa0d13555) :=
  labelled_rule c4bf5d5bfa0d13555 cbc1735fb139a9c07 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @ccafac8a2218366c3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1fde2befff71ecbe : Rule (edge c4bf5d5bfa0d13555) :=
  labelled_rule c4bf5d5bfa0d13555 c4781a4657d72e7b6 ce44445b72b5762a3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c766edbf9fc969c15) (by decide) (by decide)

def cab262b04ca1ab781 : Rule (edge c9cbafb5bf821c166) :=
  labelled_rule c9cbafb5bf821c166 c0fdc9cd63547ed28 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cf4d2b5deedec83fd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2deece0da221bd82 : Universal (edge cbe1bc80de43f45f8) 19 :=
  combine_pieces cbe1bc80de43f45f8 c24fcced8f2a8fb0e ca5192d89a7c9ab17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    11 12 (by exact @c0b033d90cc63bfc9) (by exact @c1082cbc7847640db) (by decide) (by decide)

def c4c65e5acdea31710 : Rule (edge c454294c5ff8f34b0) :=
  labelled_rule c454294c5ff8f34b0 c4e26c3882a104f28 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c4cf5cb54401d04ed) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c39c49f68ccde71ba : Rule (edge c454294c5ff8f34b0) :=
  labelled_rule c454294c5ff8f34b0 c4781a4657d72e7b6 c4b6e0617ffd2f07d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c46454e431b8f3144) (by decide) (by decide)

def c0b07b2370913088a : Rule (edge cb76a0407475f80c4) :=
  labelled_rule cb76a0407475f80c4 c0ba50512f5ac9f8f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c20db9c0442e49bac) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccf718412b0931939 : Universal (edge c508d653cd5e97372) 20 :=
  combine_pieces c508d653cd5e97372 c83ff3929a3dc0067 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @c6b6d77a3a7fa65e5) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c0e5411f6241f4271 : Universal (edge c6deb34c72f4d44b0) 19 :=
  combine_pieces c6deb34c72f4d44b0 c83ff3929a3dc0067 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inl 9, .inl 10, .inl 11]).get
    19 1 (by exact @c6b6d77a3a7fa65e5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cde0f7044a07667dd : Universal (edge c177950112456ca6a) 17 :=
  by_window ([c645a51cd618d8caa, cb772ffbebd3350e4] : List (Rule (edge c177950112456ca6a))).get 17 6 0 (by decide) (by decide)

def c2a52d2a7966e4204 : Rule (edge c1a519ca8edad9e3a) :=
  labelled_rule c1a519ca8edad9e3a c2c66050ae14169d9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cdab35f3a9a996da7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccf0c667bb164ecd8 : Universal (edge c44a2e1bf24a6115a) 25 :=
  by_window ([c79036baba1fe0c98, cfd68984d3e22bf1a] : List (Rule (edge c44a2e1bf24a6115a))).get 25 7 0 (by decide) (by decide)

theorem c23a1d5a5864b27cd : Universal (edge ccc09112a4cd7843f) 18 :=
  combine_pieces ccc09112a4cd7843f c2d130bf4ea88cfed ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9]).get
    15 8 (by exact @c6d32b1fbc2ceed17) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c93f2fa8c4cdbaf8a : Rule (edge cd8c9484ad25a9a8e) :=
  labelled_rule cd8c9484ad25a9a8e c3834ffedc02424f1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c2d777561f9cd0f97) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce21b44d35f675607 : Rule (edge cb425748fb4890963) :=
  labelled_rule cb425748fb4890963 c333a878e83ea8d96 ca03333474b81e06e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c3b4b12f0b79aede5) (by decide) (by decide)

theorem cb575cb34d30aebfd : Universal (edge c6f868691dfe99801) 19 :=
  combine_pieces c6f868691dfe99801 c24fcced8f2a8fb0e ceb34067857ab8f85 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    11 12 (by exact @c0b033d90cc63bfc9) (by exact @c33ab4d1a1c487680) (by decide) (by decide)

def c7115d24a0902cd2c : Rule (edge ce32184f634ed8f37) :=
  labelled_rule ce32184f634ed8f37 c82c4e084a7964eb2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c67c688cd8034b749) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfd09a09b028b5fdb : Universal (edge ca251e504a8c6f077) 20 :=
  combine_pieces ca251e504a8c6f077 c24fcced8f2a8fb0e c76ca2a0d7426c5f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    11 13 (by exact @c0b033d90cc63bfc9) (by exact @c00a72f8e35bcbdfa) (by decide) (by decide)

theorem c4eca10ac70f8602b : Universal (edge c298c6572174a3854) 20 :=
  combine_pieces c298c6572174a3854 cf69b0f820ea9885f ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @cbf048e329767f28e) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c1e7a953e36cab0f8 : Universal (edge c6b11695703b4b9da) 19 :=
  combine_pieces c6b11695703b4b9da cf69b0f820ea9885f c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inl 9, .inl 10, .inl 11]).get
    19 1 (by exact @cbf048e329767f28e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c458327bab7fdaa50 : Universal (edge cb1f7587a809a604b) 18 :=
  combine_pieces cb1f7587a809a604b c24fcced8f2a8fb0e c37c921cec05adb2f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 7, .inr 8]).get
    11 11 (by exact @c0b033d90cc63bfc9) (by exact @c2930628c7cb03563) (by decide) (by decide)

theorem cff5b51be7cf3b50c : Universal (edge c863927c1a0d2aaa2) 13 :=
  ScoreSeed.by_scores ([c3bce482e153a731c, c450aeca576d35b5c, c59377c6b5138028a, c7091d2f7936e46dc] : List (Rule (edge c863927c1a0d2aaa2))).get 13 4 6 (by decide) c9fa9ed95df8a1dcd

def cb6768793e7c85350 : Rule (edge c0b05aa3b96df34d5) :=
  labelled_rule c0b05aa3b96df34d5 c506505ea77394bb5 c9e92f104b09999a6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c9f1c7b23e3c54f8b) (by decide) (by decide)

theorem c1d98da1290930154 : Universal (edge c3d714f0133c1f235) 26 := by
  intro V _ R law room; exact single c763f266b524bb414 R law (by change 26≤_; omega)

theorem c246a30fa9dd85a16 : Universal (edge c2145639a844fd97b) 29 :=
  ScoreSeed.by_scores ([cd942ed68df957aed, c6d8ace139d9b74c7] : List (Rule (edge c2145639a844fd97b))).get 29 12 16 (by decide) c8fc4e490a2b2ede6

theorem cc1f8d0fb01c64d8a : Universal (edge c68cb637b25de4ff3) 31 :=
  ScoreSeed.by_scores ([cfd608add9c1f147b, c6a2542a47d5d4981] : List (Rule (edge c68cb637b25de4ff3))).get 31 13 17 (by decide) c497064bfccccb79b

theorem ce2b8a48d25ae5faf : Universal (edge cf3e40c8cbd50f5f6) 19 :=
  combine_pieces cf3e40c8cbd50f5f6 cc12a6fff8999a0b7 cb60b09cc919998dc ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @c998b26ae4c401cc9) (by exact @c7a25b180f31a7326) (by decide) (by decide)

def ce2277bba080a7b80 : Rule (edge c7e3c5afb8684fa61) :=
  labelled_rule c7e3c5afb8684fa61 c506505ea77394bb5 c4ffc577d7078fad2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c2d01edac2525b186) (by decide) (by decide)

theorem cc4b16d3428af0e9b : Universal (edge c1ade28b1c8fc1368) 23 :=
  by_window ([cf2cb62879d3ac1e1, c6899146404bc952b] : List (Rule (edge c1ade28b1c8fc1368))).get 23 0 8 (by decide) (by decide)

theorem ced9d1b6e9019eb54 : Universal (edge c8dac7523d4a753b5) 21 :=
  LeafCertificates.relabel c8dac7523d4a753b5 cc69edf312c47b698 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cc147a33b6031e56c) (by decide)

theorem c9c53fc25183acd66 : Universal (edge c7bbec32e0d0a1718) 19 :=
  combine_pieces c7bbec32e0d0a1718 cc12a6fff8999a0b7 c35b62040b618451f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @c998b26ae4c401cc9) (by exact @c728067bb6466549c) (by decide) (by decide)

theorem c1564519d4e1a1771 : Universal (edge c2ba0fc164e09aa2d) 20 :=
  combine_pieces c2ba0fc164e09aa2d cc12a6fff8999a0b7 c67db83ab12d4dda0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @c998b26ae4c401cc9) (by exact @c215ccac60e79b58f) (by decide) (by decide)

def cf844b1261c00c304 : Rule (edge c46210527af71971b) :=
  labelled_rule c46210527af71971b c506505ea77394bb5 c74a5ed8b4549628c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c98d538edd9b064b5) (by decide) (by decide)

theorem c048a6e54eb5f3daa : Universal (edge c0d2eac7b9dac943a) 21 :=
  combine_pieces c0d2eac7b9dac943a cc12a6fff8999a0b7 c74a5ed8b4549628c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @c998b26ae4c401cc9) (by exact @c98d538edd9b064b5) (by decide) (by decide)

theorem c5852a055bd78a0a2 : Universal (edge c808292fa740beb1a) 33 :=
  PortOrder.by_crossing ([c6e8f47b59778ca61] : List (Rule (edge c808292fa740beb1a))).get ([c95d3797e07f1a42d, cefb6c982767886cf] : List (PortOrder.Rule (edge c808292fa740beb1a))).get 33 16 (by decide) (by decide) (by decide)

theorem c44ec4a4043473516 : Universal (edge c4324222dc680f01a) 35 :=
  PortOrder.by_crossing ([c1ce216fc97b1cfc9] : List (Rule (edge c4324222dc680f01a))).get ([c2b8bfb3f804d85ae, cb774a547ba0e7310] : List (PortOrder.Rule (edge c4324222dc680f01a))).get 35 17 (by decide) (by decide) (by decide)

theorem cdd34b2d12163b14b : Universal (edge c982dcffe89ee5711) 22 :=
  ScoreSeed.by_scores ([ca522767210723bc5, c811de9e8a04e310e] : List (Rule (edge c982dcffe89ee5711))).get 22 9 12 (by decide) c6639a992b7cf4c36

theorem cb4699008df56d1df : Universal (edge ce790f7197a42181e) 24 :=
  ScoreSeed.by_scores ([c174d4dc8aec91fef, c192be7f8fe0011d9] : List (Rule (edge ce790f7197a42181e))).get 24 11 13 (by decide) c9578383ce5541412

theorem ceb83bce76603554c : Universal (edge cff9eb1795b45b874) 26 := by
  intro V _ R law room; exact single c2cba2d1ee7fe05ce R law (by change 26≤_; omega)

theorem s36r0t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c859c51c0fc0ba3c5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cecf03f185cd5ecb6) (by decide)

theorem cacb79400e19b8af0 : Universal (edge c98b15649f596483e) 31 :=
  ScoreSeed.by_scores ([c2f154b55dfdcbfe0, ce1af16de126be44b] : List (Rule (edge c98b15649f596483e))).get 31 13 17 (by decide) c22286495674fc2bc

theorem cf9abee8a140f630f : Universal (edge c202d9703cc3cdc20) 19 :=
  combine_pieces c202d9703cc3cdc20 c5c6a01b68ef7f63f c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 8 (by exact @cb192a34b6bfb6bb2) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def cce355ca1079acf2a : Rule (edge c2156f26585c789a3) :=
  labelled_rule c2156f26585c789a3 c506505ea77394bb5 cd947ae8258b97972 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c635f5458ecca9454) (by decide) (by decide)

def cc4adc40496f150f4 : Rule (edge cd99272c19d8984c1) :=
  labelled_rule cd99272c19d8984c1 c506505ea77394bb5 cb69d51f8099fb01d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c825f591ed7046a8b) (by decide) (by decide)

theorem cc9fd134a26711cf8 : Universal (edge c1252592d15a6063d) 23 :=
  combine_pieces c1252592d15a6063d c3e2bf66ed6b41059 c7f06bc54320bc4a9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 13 (by exact @ce785ef0f05a6bdac) (by exact @c653077d00159c1f4) (by decide) (by decide)

theorem c70123b679632bb3a : Universal (edge c784d9745aa97b1af) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c784d9745aa97b1af))).get ([c65a85346d027630f, cb20cb9a581527bed] : List (PortOrder.Rule (edge c784d9745aa97b1af))).get 31 15 (by decide) (by decide) (by decide)

theorem ccc3b1eb01af1a6a9 : Universal (edge ca1c68129a9364503) 19 :=
  combine_pieces ca1c68129a9364503 cdf14b4165043bd9d c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 8 (by exact @c3b805c14293a51dd) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem cb0b5c20d2d823106 : Universal (edge c50e7ecc820d4ab60) 19 :=
  combine_pieces c50e7ecc820d4ab60 cc12a6fff8999a0b7 c0429f35d2695501d ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @c998b26ae4c401cc9) (by exact @c880be8f5c5c3eca6) (by decide) (by decide)

theorem c49eb3064d91ca263 : Universal (edge c8e711abc18806d44) 20 :=
  combine_pieces c8e711abc18806d44 cc12a6fff8999a0b7 c4535f67359c712d3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @c998b26ae4c401cc9) (by exact @cc0975b02d4ea292a) (by decide) (by decide)

theorem c745ce5c9edc732de : Universal (edge c80a537b8a091b9d9) 21 :=
  combine_pieces c80a537b8a091b9d9 cc12a6fff8999a0b7 cc5676bbe70c05cb8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10, .inr 11]).get
    12 14 (by exact @c998b26ae4c401cc9) (by exact @c4de9d471bab77f2f) (by decide) (by decide)

noncomputable def ccfba2f8f5c5b42ff : PortOrder.Rule (edge c06a2b91609a8cedc) :=
  PortOrder.labelled c06a2b91609a8cedc (PortOrder.four 0 12 6 0) (PortOrder.four 0 14 8 0) (PortOrder.four 0 14 20 0)
    (PortOrder.forests c506505ea77394bb5 cf482401a42406b39 c5c9b8f5efd202621 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf482401a42406b39 c5c9b8f5efd202621 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c786ead8c52574a78) (by exact @ca50dab52ff141f32) (by exact @c7227043c9b76d235))
    ccaff0c408a8c2ca7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c06a2b91609a8cedc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf482401a42406b39 c5c9b8f5efd202621 c506505ea77394bb5) p)) (ccaff0c408a8c2ca7 e.1) (ccaff0c408a8c2ca7 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c526d44a8f70edf08 : Universal (edge c2d6961b5c239b585) 22 :=
  by_window ([cf503e319eb4f6ff7] : List (Rule (edge c2d6961b5c239b585))).get 22 11 0 (by decide) (by decide)

theorem cdf1b58cc386dfb85 : Universal (edge c0d96cd11d5d134af) 26 := by
  intro V _ R law room; exact single c86e6566bbd628cef R law (by change 26≤_; omega)

theorem c72ea01229ed7a67b : Universal (edge c5ebfcd6d45ec0bfb) 14 :=
  by_window ([cc46a04d6597c0289] : List (Rule (edge c5ebfcd6d45ec0bfb))).get 14 0 7 (by decide) (by decide)

theorem c4d928f8f1e2b4efb : Universal (edge c04c46c2f933031cd) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c04c46c2f933031cd))).get ([ccd20532c9f46c97f] : List (PortOrder.Rule (edge c04c46c2f933031cd))).get 36 18 (by decide) (by decide) (by decide)

theorem c62f9716c9c4bbefe : Universal (edge cffa103db2123e42a) 18 :=
  by_window ([c7235f80d7a90f42b] : List (Rule (edge cffa103db2123e42a))).get 18 0 9 (by decide) (by decide)

theorem cc3a22603c4938766 : Universal (edge cc52507e4dfb74ac7) 20 :=
  by_window ([c78c13162f339c2ed] : List (Rule (edge cc52507e4dfb74ac7))).get 20 0 10 (by decide) (by decide)

noncomputable def c146948eb1574bdb3 : PortOrder.Rule (edge c5d58751e2af3cd45) :=
  PortOrder.labelled c5d58751e2af3cd45 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 20 0) (PortOrder.four 0 20 20 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cbf52bc829edbf465 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e cbf52bc829edbf465 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c8a2ee9c1251befea) (by exact @c7227043c9b76d235))
    c7e7b126401922529 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5d58751e2af3cd45.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cbf52bc829edbf465 c506505ea77394bb5) p)) (c7e7b126401922529 e.1) (c7e7b126401922529 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc4b2cf3fa919091a : Rule (edge c01fd8ededcf384ec) :=
  labelled_rule c01fd8ededcf384ec c1e41cb5739da64ca c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @ccf1393bdb8d7aad6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c847320f3766e07c4 : Universal (edge c5c00eaf3fc9cca36) 18 :=
  combine_pieces c5c00eaf3fc9cca36 c8342a5b5df165946 c5653410f4c615d03 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 7 (by exact @c9c1c655d7269af18) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def ca301368e94a19a76 : Rule (edge c8caa6e8fe3dc9524) :=
  labelled_rule c8caa6e8fe3dc9524 c110af41c044290ea c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c0b974473e8caba4c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1d2e94214e2f4355 : Universal (edge c8518813f4755f472) 19 :=
  combine_pieces c8518813f4755f472 c8342a5b5df165946 c27f045482b4c24b2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 9 (by exact @c9c1c655d7269af18) (by exact @c76806c73759d4979) (by decide) (by decide)

def c0a48bd525d415e5e : Rule (edge cb015b1cfe4849575) :=
  labelled_rule cb015b1cfe4849575 cfddf6a84e2cacf86 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cbe4a201bf8452c0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c92e53b86bd9cdc35 : Universal (edge c64d6a31b82f3053d) 21 :=
  combine_pieces c64d6a31b82f3053d c8342a5b5df165946 c34c48e5c53b21761 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    18 11 (by exact @c9c1c655d7269af18) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem ce4ae764cf0a0e8c2 : Universal (edge c98a3cbfa22b7804f) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c98a3cbfa22b7804f))).get ([c9e367929166f4bd8] : List (PortOrder.Rule (edge c98a3cbfa22b7804f))).get 36 18 (by decide) (by decide) (by decide)

theorem cfc77554a3be13271 : Universal (edge c64046fe089281e2f) 16 :=
  by_window ([cc03d11420199e520, c8550412891679da3] : List (Rule (edge c64046fe089281e2f))).get 16 7 0 (by decide) (by decide)

def cc8257725688e456f : Rule (edge c51fe8eb05e5fedac) :=
  labelled_rule c51fe8eb05e5fedac cb48a54b09c22d2d8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @c110acec10814dfea) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c72f0869a01a0e5f9 : Universal (edge c583c43f301c06fa4) 27 :=
  combine_pieces c583c43f301c06fa4 c8342a5b5df165946 c0c45fca790d3561d ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c9c1c655d7269af18) (by exact @c93ef76c701161984) (by decide) (by decide)

theorem cdb59f36014a9d57d : Universal (edge c3425f5a777bbdc60) 29 :=
  combine_pieces c3425f5a777bbdc60 c8342a5b5df165946 c8d09f03e8ac59138 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    18 19 (by exact @c9c1c655d7269af18) (by exact @cca6c97a382befc21) (by decide) (by decide)

theorem c92d14ad14836a51d : Universal (edge c740652ed3a8bcd23) 19 :=
  combine_pieces c740652ed3a8bcd23 c8342a5b5df165946 c65e7cadb0bbe655b ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 9 (by exact @c9c1c655d7269af18) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c0b1471062353b395 : Universal (edge c5a42c675fcb9e182) 13 :=
  combine_pieces c5a42c675fcb9e182 c59e728f6f1e00491 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8]).get
    13 4 (by exact @c31a88c7529f49efb) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cdeeb87083175e853 : Universal (edge ccd8ddf4ff26cae4b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccd8ddf4ff26cae4b))).get ([cee088a3ae8dec2dd] : List (PortOrder.Rule (edge ccd8ddf4ff26cae4b))).get 36 18 (by decide) (by decide) (by decide)

theorem c379047ed40c26075 : Universal (edge cef5e15641f4e91c5) 16 :=
  by_window ([c4ae6334ba1998328, c63e90d05becf4dc3] : List (Rule (edge cef5e15641f4e91c5))).get 16 6 0 (by decide) (by decide)

theorem ccfb4743ef289ca43 : Universal (edge c549a4a394c169818) 15 :=
  combine_pieces c549a4a394c169818 c950e2680d78b690a c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 1 (by exact @c36c912e33654c194) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c266e2f2e37eefa9d : Universal (edge cdb93c52b379a5c64) 27 :=
  combine_pieces cdb93c52b379a5c64 c8342a5b5df165946 ca2bb61f200a52868 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c9c1c655d7269af18) (by exact @c78fb8be97969d509) (by decide) (by decide)

theorem c9459db6f55538354 : Universal (edge c6f9d98dda35a0651) 21 :=
  combine_pieces c6f9d98dda35a0651 c8342a5b5df165946 c93b14bb413803bef ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    18 11 (by exact @c9c1c655d7269af18) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem cbbc5b041e82dbdb4 : Universal (edge c6ebda6ba9afdb208) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6ebda6ba9afdb208))).get ([cca0539bc5ffca788] : List (PortOrder.Rule (edge c6ebda6ba9afdb208))).get 36 18 (by decide) (by decide) (by decide)

theorem c67e4b72daa25f1f9 : Universal (edge c440204a154c33d6c) 21 :=
  combine_pieces c440204a154c33d6c c79c1ba42a2237d4c ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 11 (by exact @c95ec20a53d489356) (by exact @c68464053bd157197) (by decide) (by decide)

theorem ccadd728ca4a1a513 : Universal (edge cdac106a72b4a8fbf) 15 :=
  LeafCertificates.relabel cdac106a72b4a8fbf c563b7edbeec68fe2 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c11b5826010ceabb2) (by decide)

theorem c67844288a9886d91 : Universal (edge c7e24bf6e546fb4ca) 20 :=
  combine_pieces c7e24bf6e546fb4ca c362ab4eced231021 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c96b69cde6ba01b76) (by exact @c68464053bd157197) (by decide) (by decide)

theorem cb600e40204bf4739 : Universal (edge c457e1a1657add36a) 15 :=
  combine_pieces c457e1a1657add36a c362ab4eced231021 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @c96b69cde6ba01b76) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c9e09971b283c0341 : Rule (edge c7df8c8389abae15e) :=
  labelled_rule c7df8c8389abae15e c506505ea77394bb5 c696da4b7337e89d2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c328ecb98a8233b29) (by decide) (by decide)

theorem c4740a3aa175d3662 : Universal (edge c0cc4524b0dd9899b) 12 :=
  combine_pieces c0cc4524b0dd9899b cd157e67521088db0 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @c290158457b2b71a5) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c14a96118a0403200 : Universal (edge c1cfbe2f68ae274c1) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1cfbe2f68ae274c1))).get ([c29c9c3b12edd4e10, c394ec5050ef6fe13] : List (PortOrder.Rule (edge c1cfbe2f68ae274c1))).get 28 14 (by decide) (by decide) (by decide)

theorem c297b6c0883e2248c : Universal (edge c5dfcc525b220da7f) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5dfcc525b220da7f))).get ([cd4d2c8ac08f68e54, c39ecff9a9c298bb3] : List (PortOrder.Rule (edge c5dfcc525b220da7f))).get 30 15 (by decide) (by decide) (by decide)

theorem cd2bf740a922c3b68 : Universal (edge c32685a8c6e4e7e5f) 11 :=
  combine_pieces c32685a8c6e4e7e5f c6c3f2b04ab1b9833 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @cd8cc5cce188ebfa8) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c3cc871073b216373 : Rule (edge c4ad45b036838b27d) :=
  labelled_rule c4ad45b036838b27d c887b73ee979f0159 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c36186f8c28916b6c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdbf53b9c31dd04cb : Universal (edge c8bc0d90556870594) 16 :=
  by_window ([c4c78dc15c14c4aab, c7aa6740312b4e875] : List (Rule (edge c8bc0d90556870594))).get 16 0 8 (by decide) (by decide)

def cf29616eb9dceb52d : Rule (edge cd8d7cd49e045951f) :=
  labelled_rule cd8d7cd49e045951f c2a1b92b0122188a9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c17d3f1d623fd0538) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2337ebcc71e3dfa7 : Rule (edge c95e5ab03a5625f61) :=
  labelled_rule c95e5ab03a5625f61 cba13ca10ec862fd8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c5f33fd12c47d6e42) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc965c9300f7543f4 : Universal (edge c4ac4039edefebcb2) 22 :=
  by_window ([c218accd25b4ede44] : List (Rule (edge c4ac4039edefebcb2))).get 22 0 11 (by decide) (by decide)

theorem ca153b4e09c546a48 : Universal (edge cf4902d6a8cc42678) 24 := by
  intro V _ R law room; exact single c380281cd118c3557 R law (by change 24≤_; omega)

theorem c296680232a021c24 : Universal (edge c92bb701aa1eaebb0) 26 := by
  intro V _ R law room; exact single ce9888afa3c66f4f2 R law (by change 26≤_; omega)

theorem cf44051b0614fab91 : Universal (edge cbcc8636216fce5f9) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbcc8636216fce5f9))).get ([c9aada2945dbd8217] : List (PortOrder.Rule (edge cbcc8636216fce5f9))).get 32 16 (by decide) (by decide) (by decide)

theorem c4a1742e5d996ca71 : Universal (edge c57d0dfabeaed50d9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c57d0dfabeaed50d9))).get ([cface98fe745e6145] : List (PortOrder.Rule (edge c57d0dfabeaed50d9))).get 36 18 (by decide) (by decide) (by decide)

theorem c83b9931f29b159cf : Universal (edge c6e13a180672fba1c) 20 :=
  by_window ([c55209681f088a7fc] : List (Rule (edge c6e13a180672fba1c))).get 20 0 10 (by decide) (by decide)

def ce026d65b5ddcdd01 : Rule (edge cf9bb9c57d77f7e2c) :=
  labelled_rule cf9bb9c57d77f7e2c cfc857e838eb5b67e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c5dc6ef16e5ea0e62) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c84fdf754e2b41e9f : Universal (edge c660f064d6b3a1e01) 18 :=
  combine_pieces c660f064d6b3a1e01 cc704fa3caf3e1f15 c5653410f4c615d03 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 7 (by exact @c95627e099e7fa4d5) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def cd77a10772c605d05 : Rule (edge c207cf4f78e1f61b4) :=
  labelled_rule c207cf4f78e1f61b4 c1559c7adcc0f7be9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c7e96da007f605aac) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2b312797720a0d24 : Universal (edge c89b865085425de49) 19 :=
  combine_pieces c89b865085425de49 cc704fa3caf3e1f15 c27f045482b4c24b2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 9 (by exact @c95627e099e7fa4d5) (by exact @c76806c73759d4979) (by decide) (by decide)

def c3e3f69f07672d26e : Rule (edge c38eabd4c8a843d1a) :=
  labelled_rule c38eabd4c8a843d1a c4741e996efb2486e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c284ac87b680aa6da) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4e521516e4dc1b38 : Universal (edge c25f8c332428b7189) 20 :=
  by_window ([ca25e29f912034875, ce46fabde3b775aed] : List (Rule (edge c25f8c332428b7189))).get 20 0 10 (by decide) (by decide)

theorem c12c58f6e4326a317 : Universal (edge c9d0527cc4234469d) 21 :=
  by_window ([ce067009a42dcbd61, c4430651b9d25d5d7] : List (Rule (edge c9d0527cc4234469d))).get 21 0 10 (by decide) (by decide)

theorem cb6518d0dbfd8c423 : Universal (edge cc647ed26ea745084) 27 :=
  combine_pieces cc647ed26ea745084 cc704fa3caf3e1f15 c0c45fca790d3561d ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c95627e099e7fa4d5) (by exact @c93ef76c701161984) (by decide) (by decide)

theorem c8abcfdd4955fd0fd : Universal (edge c7b05f49b96c4abb5) 29 :=
  combine_pieces c7b05f49b96c4abb5 cc704fa3caf3e1f15 c8d09f03e8ac59138 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    18 19 (by exact @c95627e099e7fa4d5) (by exact @cca6c97a382befc21) (by decide) (by decide)

theorem cc86ff4f0c473f1c5 : Universal (edge ca2a80f5eb13dc916) 19 :=
  combine_pieces ca2a80f5eb13dc916 cc704fa3caf3e1f15 c65e7cadb0bbe655b ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 9 (by exact @c95627e099e7fa4d5) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c4aba687fc67afcc3 : Universal (edge ca997ed49cf92c73f) 20 :=
  by_window ([c9d2695b0266e6ca6, cc8f5a444f5190c88] : List (Rule (edge ca997ed49cf92c73f))).get 20 0 10 (by decide) (by decide)

theorem cd227f8269cabff19 : Universal (edge c81be265d0fb9a0fa) 20 :=
  by_window ([c90cffd45ba86a2fa, c754beebca1a0ba77] : List (Rule (edge c81be265d0fb9a0fa))).get 20 0 10 (by decide) (by decide)

theorem c9fe44273dc019b1c : Universal (edge c5b269c875709d739) 27 :=
  combine_pieces c5b269c875709d739 cc704fa3caf3e1f15 ca2bb61f200a52868 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c95627e099e7fa4d5) (by exact @c78fb8be97969d509) (by decide) (by decide)

def c1dac2d5fffe6f807 : Rule (edge c9cabb513db3437f1) :=
  labelled_rule c9cabb513db3437f1 c506505ea77394bb5 cd7fd3e35ec8a404d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c8aa9f47a2a1ed607) (by decide) (by decide)

theorem ce7d3a883e980310d : Universal (edge cfd54b652b3e91ad2) 15 :=
  combine_pieces cfd54b652b3e91ad2 cc4135d9009cb13bf cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 7 (by exact @c392f4e6c11198586) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem c69141011e3412733 : Universal (edge cb217a9c8a334fc7e) 21 :=
  combine_pieces cb217a9c8a334fc7e c79c1ba42a2237d4c ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 11 (by exact @c95ec20a53d489356) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c97a869a1654af8dd : Universal (edge c35fd240fe8596346) 20 :=
  combine_pieces c35fd240fe8596346 c362ab4eced231021 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c96b69cde6ba01b76) (by exact @caebbbf057151104b) (by decide) (by decide)

def c5c4a3d1aaf888658 : Rule (edge ccd10b8e0e5131400) :=
  labelled_rule ccd10b8e0e5131400 c506505ea77394bb5 c428ec354c3ea5f8c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c5eab68b0dcaed403) (by decide) (by decide)

theorem c724c2dd04ab71a5f : Universal (edge cb97a5545b1656a90) 12 :=
  combine_pieces cb97a5545b1656a90 cd9cb057ac5fb72eb c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @cf74e4138d4b088fe) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cba34b91a373633ec : Rule (edge c53666c4ff700f820) :=
  labelled_rule c53666c4ff700f820 cbe09fde1a6262b37 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c36f15e8a3242af5f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c95575be807e7e5af : Universal (edge c96ff58407d940e54) 16 :=
  by_window ([c50a8a3595b55d555, cff68371bae9a1648] : List (Rule (edge c96ff58407d940e54))).get 16 0 8 (by decide) (by decide)

def c9c6ec1b8549ac300 : Rule (edge c6ec3a52f9a33f53b) :=
  labelled_rule c6ec3a52f9a33f53b c634c63154f912ddf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c12ad1893af42e5c6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5683646689414ded : Rule (edge cacd80a922d6f13f3) :=
  labelled_rule cacd80a922d6f13f3 c1dd0aae2ca831845 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c102284116d9ba273) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ceffae35bea9cc467 : Rule (edge c14d47e3d34357db8) :=
  labelled_rule c14d47e3d34357db8 c2146322074d414db c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cf2fdd10485cdab7b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c40863771c1a5c307 : Universal (edge c5187f5b9d7047be1) 20 :=
  ScoreSeed.by_scores ([ca09803461ee11242, c0591754711273913] : List (Rule (edge c5187f5b9d7047be1))).get 20 9 10 (by decide) (PortOrder.turn_middle (D:=edge c5187f5b9d7047be1) (E:=edge c9e9b3c9ef6463a41) (by decide) c5c669713686bda9e (by decide))

theorem c68ebcbce91f027b4 : Universal (edge cda9c95d526025ef8) 12 :=
  combine_pieces cda9c95d526025ef8 c6f255d8c9027dbed c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @c05f3578ca71361f4) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cdca882f067843981 : Rule (edge c1cda2ab191cfedb3) :=
  labelled_rule c1cda2ab191cfedb3 c4ebc77b695fb7bc1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cd9ef7fc85fce0c0c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c25872b4a24cb00b0 : Universal (edge c0a5685d5e5e0d5ae) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0a5685d5e5e0d5ae))).get ([cac9209a8cb6f565a] : List (PortOrder.Rule (edge c0a5685d5e5e0d5ae))).get 28 14 (by decide) (by decide) (by decide)

theorem cb33e4a760376b424 : Universal (edge cd0a871443c01d51c) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd0a871443c01d51c))).get ([c455cdd5392aa09a7] : List (PortOrder.Rule (edge cd0a871443c01d51c))).get 30 15 (by decide) (by decide) (by decide)

theorem c2df5c74594f8b98f : Universal (edge ca38744c524575037) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca38744c524575037))).get ([c6d1ab27ae870f9e3] : List (PortOrder.Rule (edge ca38744c524575037))).get 32 16 (by decide) (by decide) (by decide)

theorem c1a0eaf6bbdf26875 : Universal (edge cf1b537eefe2bea0e) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf1b537eefe2bea0e))).get ([c5665ca82ee0051bf] : List (PortOrder.Rule (edge cf1b537eefe2bea0e))).get 36 18 (by decide) (by decide) (by decide)

theorem ce6e25345fc57f36e : Universal (edge ccdf888821c5640c1) 10 :=
  combine_pieces ccdf888821c5640c1 c799c2a9c2039b151 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @cb2d8d0798cef3c69) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c4fa5d0bc82c9309a : Rule (edge cc7a04426b8712f82) :=
  labelled_rule cc7a04426b8712f82 ca5bfb18f48cde0c4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c9caf94b3a7b3209e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce45b595c54001d3b : Universal (edge c28cd19fc12ac6a64) 16 :=
  combine_pieces c28cd19fc12ac6a64 cf7577fc022894bd8 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @ced35cd7b3b5cdd62) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c9131596c27b45b0a : Universal (edge c5bf094dd8bfd1530) 16 :=
  by_window ([c7d66dc3eac6b98d5, ca086fe1fc7ff1f8b] : List (Rule (edge c5bf094dd8bfd1530))).get 16 0 8 (by decide) (by decide)

def c1741e68f28d1d6b4 : Rule (edge cec989a2ba74f3943) :=
  labelled_rule cec989a2ba74f3943 cc37a004a935797b1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c5082f7b877e1acb9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4123b2da02347205 : Rule (edge c232a8b8f6a356113) :=
  labelled_rule c232a8b8f6a356113 cc28c76383c1a9c1d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cd630ed4285a738df) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c26bbe67ef4598a5d : Universal (edge c9c4fa096115939a3) 21 :=
  combine_pieces c9c4fa096115939a3 c7124ec7953ca1e8d c34c48e5c53b21761 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    17 11 (by exact @cebb1da8e820cb6ab) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem cb60e98719be5bb58 : Universal (edge c841733e9a6be86e3) 23 :=
  combine_pieces c841733e9a6be86e3 c7124ec7953ca1e8d c96c41e37559dd2b6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7]).get
    17 13 (by exact @cebb1da8e820cb6ab) (by exact @cbc9e560ed3051062) (by decide) (by decide)

theorem c58831c029376f13d : Universal (edge c2b44bf1151dd8f79) 16 :=
  by_window ([c54a2e91c7d08e514, c15891c487927c168] : List (Rule (edge c2b44bf1151dd8f79))).get 16 0 8 (by decide) (by decide)

theorem c231e610b55d32a46 : Universal (edge cc31215622ab5ca2b) 21 :=
  combine_pieces cc31215622ab5ca2b c7124ec7953ca1e8d c16c79a23bb67a484 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    17 11 (by exact @cebb1da8e820cb6ab) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem c04079108211a5810 : Universal (edge ccc29d0ce2539a4cd) 23 :=
  combine_pieces ccc29d0ce2539a4cd c7124ec7953ca1e8d c1e9a23e9944f1979 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7]).get
    17 13 (by exact @cebb1da8e820cb6ab) (by exact @cc1895bc35dc55235) (by decide) (by decide)

theorem cb1587edd51fc53dd : Universal (edge cceffa7222a10188b) 21 :=
  combine_pieces cceffa7222a10188b c7124ec7953ca1e8d c93b14bb413803bef ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    17 11 (by exact @cebb1da8e820cb6ab) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem c2eac77efd65f8560 : Universal (edge c0b59bc8fe857233a) 20 :=
  by_window ([c2964eef8d65eaabc, cc5cb17c6a42efacb] : List (Rule (edge c0b59bc8fe857233a))).get 20 0 10 (by decide) (by decide)

theorem ce946d2d3f83175b7 : Universal (edge c0f1d05eb4b4b5244) 14 :=
  by_window ([cbf765535f927147b, c91dec27ac26b6f64] : List (Rule (edge c0f1d05eb4b4b5244))).get 14 0 7 (by decide) (by decide)

theorem c3f72dc61078650b2 : Universal (edge cc8529362840c2b67) 16 :=
  by_window ([c8139d8f4ca39a1ec, ce6ed76b4f562e085] : List (Rule (edge cc8529362840c2b67))).get 16 0 7 (by decide) (by decide)

def cd7a2e0d00587ffaf : Rule (edge c4309eb68c944f112) :=
  labelled_rule c4309eb68c944f112 c506505ea77394bb5 c71b571141d3a40b4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c45ff22856c6dcdde) (by decide) (by decide)

theorem c85e235dedf2e152c : Universal (edge cc8792e6c04424349) 19 :=
  by_window ([c98aa43df7e28510c, c2bd9e9fd412c1851] : List (Rule (edge cc8792e6c04424349))).get 19 0 7 (by decide) (by decide)

theorem c85c747cb9cbae0bb : Universal (edge c39efeaa98b4e0e9f) 16 :=
  by_window ([ce6390302a96c98c5, c872738bd2220ab08] : List (Rule (edge c39efeaa98b4e0e9f))).get 16 0 8 (by decide) (by decide)

theorem c8a010306932f492a : Universal (edge c639f8a1674aea34c) 10 :=
  LeafCertificates.relabel c639f8a1674aea34c c5a892628da37567a ([1, 2, 3, 0, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @c66b682fdcb75905e) (by decide)

theorem c995d6a086817811c : Universal (edge c0719fe0f760358d2) 8 :=
  LeafCertificates.relabel c0719fe0f760358d2 c4aaedb00071d6d67 ([1, 2, 3, 0, 4, 5, 6]).get false (by decide) (by decide) (by exact @cd5c538e2ec6f897e) (by decide)

def c1b6d3c11dc95a0ab : Rule (edge c74198370ca6f1952) :=
  labelled_rule c74198370ca6f1952 c506505ea77394bb5 c9d600f894d57c86a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ())]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c33bb640c5a97a604) (by decide) (by decide)

def c397862104c8c60d6 : Rule (edge c0138dd6f6e593a7e) :=
  labelled_rule c0138dd6f6e593a7e c318e866e782d32cc c2b53120efbd7aed7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @cc7f409e4c55bf043) (by decide) (by decide)

theorem cdbaa944ea29fe234 : Universal (edge ce2f766f3965de638) 16 :=
  by_window ([c95b77e77157756ff, c724fe930f37c879b, c09da85e6a38bb096] : List (Rule (edge ce2f766f3965de638))).get 16 0 8 (by decide) (by decide)

def cd19783ffdcc4f6d5 : Rule (edge caf1eff80f7cefc7c) :=
  labelled_rule caf1eff80f7cefc7c c318e866e782d32cc c3782915105e7e428 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @cdc2b1b079392c4a9) (by exact @cea7cef40601bcac0) (by decide) (by decide)

theorem c424680a59ddc3997 : Universal (edge c7e14f38b784e7b18) 7 :=
  combine_pieces c7e14f38b784e7b18 c2b53120efbd7aed7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @cc7f409e4c55bf043) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ccd12529cc0909f45 : Rule (edge ce292d54dc114991a) :=
  labelled_rule ce292d54dc114991a c506505ea77394bb5 c386e92ceb651f8fa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c1e1fde2794a7e4d5) (by decide) (by decide)

def cdc0ab45000a8aa71 : Rule (edge c5faee841ae8c69ce) :=
  labelled_rule c5faee841ae8c69ce cf6e31052a120d75e c6a2a73cc69847c07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 11 (by exact @c7a9b827b73cf5980) (by exact @cd2ff7aa977527d65) (by decide) (by decide)

def c71a15d5c4f1bb40d : Rule (edge c6913c19c9a9957fa) :=
  labelled_rule c6913c19c9a9957fa c318e866e782d32cc c18811aacbb4254e5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 12 (by exact @cdc2b1b079392c4a9) (by exact @cbc2e149be66b2a55) (by decide) (by decide)

noncomputable def c4cad99cb84181f32 : PortOrder.Rule (edge c13fab07eddbb4b04) :=
  PortOrder.labelled c13fab07eddbb4b04 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ccc80e5f66e4de16b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 ccc80e5f66e4de16b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c8c023cea81e09edb) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c13fab07eddbb4b04.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ccc80e5f66e4de16b c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c052173ae816c188a : Universal (edge c8c55c3c6667d93e5) 12 :=
  by_window ([ce545535f1c021746, c999b939930eb5529] : List (Rule (edge c8c55c3c6667d93e5))).get 12 5 0 (by decide) (by decide)

theorem cdde40388d490a609 : Universal (edge c7560227a30d21265) 17 :=
  combine_pieces c7560227a30d21265 c34528b204d6d708e c5b50567009aa4ee6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @ccd00be39ba661236) (by exact @ce180452a39360fe0) (by decide) (by decide)

def ca6a16fe204f09b43 : Rule (edge c91302c306f2abd8e) :=
  labelled_rule c91302c306f2abd8e cafd9ada7b50ebc86 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @ce0c882adf957f1c3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c19965ff63560fc11 : Rule (edge c46875971478dfab4) :=
  labelled_rule c46875971478dfab4 c23c160a343dda29e c2b53120efbd7aed7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @cc7f409e4c55bf043) (by decide) (by decide)

theorem cdd2abb4fab72b755 : Universal (edge c48ccc793befd152b) 16 :=
  by_window ([c544c8fca61ae4570, c35c2f9309ab961ce, c2e479e31a636baac] : List (Rule (edge c48ccc793befd152b))).get 16 6 0 (by decide) (by decide)

def c71aa711e028202d5 : Rule (edge c808a6665fed3ac0d) :=
  labelled_rule c808a6665fed3ac0d c3f6352820471d48b c5f2da4e15b509d7d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 16 (by exact @cd861718e78dd3fa6) (by exact @c826d99fbd1d1a0e7) (by decide) (by decide)

def c744efb0b54f7a782 : Rule (edge c6b9400dfe3b914ea) :=
  labelled_rule c6b9400dfe3b914ea c318e866e782d32cc c7a6ae69638d2fc56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @ccededbafcdb2d428) (by decide) (by decide)

def c39835fb43877fdbf : Rule (edge cde154ec02cc184e9) :=
  labelled_rule cde154ec02cc184e9 c318e866e782d32cc c0a5632c1312041fb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c6307ffe3b0a8a31e) (by decide) (by decide)

def c934385c4f0c8184d : Rule (edge cde154ec02cc184e9) :=
  labelled_rule cde154ec02cc184e9 ca62d18ca48b3dfa8 cb437ef57cee460c9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 15 (by exact @c0438b30a0b68fe7b) (by exact @c609b95e552e7cf4d) (by decide) (by decide)

def c2eb5fd7f84ff4d58 : Rule (edge c284ed4125a0410f0) :=
  labelled_rule c284ed4125a0410f0 cdff7071f647c71e2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c66204c9eeffb8f51) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0d823c3cbc4df2a9 : Universal (edge c9357683487b3ef4a) 8 :=
  combine_pieces c9357683487b3ef4a c2b53120efbd7aed7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @cc7f409e4c55bf043) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cea3b8a0b409b6d4b : Rule (edge cce9fc33ae08b6d89) :=
  labelled_rule cce9fc33ae08b6d89 c506505ea77394bb5 cfb0604fbb5a9f63f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cce2cc9945c5d9865) (by decide) (by decide)

theorem c970a5ae0c2127b13 : Universal (edge c887a61ff125d5d62) 22 :=
  by_window ([c75c67999cc4f6267] : List (Rule (edge c887a61ff125d5d62))).get 22 0 11 (by decide) (by decide)

theorem c8b9d6d6e10656c7d : Universal (edge c8fae1a8704e583b8) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8fae1a8704e583b8))).get ([c27a64c046cc886eb] : List (PortOrder.Rule (edge c8fae1a8704e583b8))).get 30 15 (by decide) (by decide) (by decide)

theorem c7e10ba748b5a67bb : Universal (edge cae69a0da664992af) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cae69a0da664992af))).get ([cd88851eb9fa97302] : List (PortOrder.Rule (edge cae69a0da664992af))).get 32 16 (by decide) (by decide) (by decide)

theorem c6205af26cbc40e15 : Universal (edge c70a0600ffe141c10) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c70a0600ffe141c10))).get ([cab172b608d0ed9d0] : List (PortOrder.Rule (edge c70a0600ffe141c10))).get 34 17 (by decide) (by decide) (by decide)

theorem c9721f3f745f2d3db : Universal (edge c95071e90d24532f4) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c95071e90d24532f4))).get ([c789088ffbe2b9f3c] : List (PortOrder.Rule (edge c95071e90d24532f4))).get 36 18 (by decide) (by decide) (by decide)

theorem c863a1a98488d5f7a : Universal (edge c7e78d8bbb82775c6) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7e78d8bbb82775c6))).get ([ca68da7b08c81529f] : List (PortOrder.Rule (edge c7e78d8bbb82775c6))).get 38 19 (by decide) (by decide) (by decide)

theorem ca0da91562bdc6c7a : Universal (edge cbb13e71984c7669d) 20 :=
  by_window ([c3aba11f8468d64e9] : List (Rule (edge cbb13e71984c7669d))).get 20 0 10 (by decide) (by decide)

def c8859fd97f7158647 : Rule (edge cbffe651c65305c80) :=
  labelled_rule cbffe651c65305c80 caee1f6fa9f11d051 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c6b6dc9d16e009114) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc9d8581745f1350d : Rule (edge c63a7a7fe04763530) :=
  labelled_rule c63a7a7fe04763530 c84d5078053e88357 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c54aba97c5d0ab118) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c27cc439f754a2887 : Universal (edge cde7ac3fa551b0aba) 18 :=
  by_window ([c1b6c3f1997a6439c, c6b986e2a8bd509c7, c094d5fe7723316be] : List (Rule (edge cde7ac3fa551b0aba))).get 18 0 8 (by decide) (by decide)

theorem c9661ee1014d19802 : Universal (edge c19ec61e856fa8bab) 20 :=
  by_window ([c7075ef539fa10514, c576e39d2a3517c38] : List (Rule (edge c19ec61e856fa8bab))).get 20 0 10 (by decide) (by decide)

theorem c6a7b318ed5f2bd90 : Universal (edge ceac1c9e58f0c4147) 21 :=
  by_window ([cf50760b63a5b2892, c08f3f762dba61d4c] : List (Rule (edge ceac1c9e58f0c4147))).get 21 0 10 (by decide) (by decide)

theorem c0710bf02930b38fc : Universal (edge c0dc47b0a51091b74) 16 :=
  combine_pieces c0dc47b0a51091b74 c5f2da4e15b509d7d ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c826d99fbd1d1a0e7) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ce6564f175b69b3c8 : Universal (edge c1788cdbadf40020c) 22 :=
  combine_pieces c1788cdbadf40020c c0c45fca790d3561d cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 12 (by exact @c93ef76c701161984) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem c8cd866c4a436a1b4 : Universal (edge c5b187d3a2fb1b44e) 19 :=
  combine_pieces c5b187d3a2fb1b44e c8d09f03e8ac59138 cbfa326a20acdc113 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 8 (by exact @cca6c97a382befc21) (by exact @c880defba1914d60c) (by decide) (by decide)

theorem ce53cf3579320f44b : Universal (edge cc70ac2acc2ec1144) 17 :=
  by_window ([c4fbf58992d1825c3, c920db67d2b5389e4, c27c7213c6dbd1158] : List (Rule (edge cc70ac2acc2ec1144))).get 17 0 8 (by decide) (by decide)

def c5ecbf168f1c281d2 : Rule (edge c247b355a39334604) :=
  labelled_rule c247b355a39334604 c79b94cfa27e67760 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ce4b4e36e7904be0e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2a1b3b28a48633fb : Universal (edge c8aa7bb7a7e88e0b6) 19 :=
  by_window ([c9da67856573dc7df, c656046fdabe83a39, c25764c222494607d] : List (Rule (edge c8aa7bb7a7e88e0b6))).get 19 0 8 (by decide) (by decide)

theorem c2eebd6723f244746 : Universal (edge c32d1a67cdb1dc0de) 20 :=
  by_window ([cc4e79f463d0c0862, cab68e7dcd2b247a1] : List (Rule (edge c32d1a67cdb1dc0de))).get 20 0 10 (by decide) (by decide)

theorem c2736b6cd93a797b1 : Universal (edge ce9d2eb2def23d9da) 16 :=
  combine_pieces ce9d2eb2def23d9da cfe84d1ea04da0720 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c137a8c0415131e25) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c506cfe4e82cdd380 : Universal (edge cadf229434975181c) 22 :=
  combine_pieces cadf229434975181c ca2bb61f200a52868 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 12 (by exact @c78fb8be97969d509) (by exact @c2285942f081c846a) (by decide) (by decide)

def c4da4924bef6a9b0e : Rule (edge cad6bd82336be7b9e) :=
  labelled_rule cad6bd82336be7b9e cdf490323a0e1e5cb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cbfa9ab530b44a3a1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cebece13804a9eecf : Rule (edge c8e57e401bad156fd) :=
  labelled_rule c8e57e401bad156fd c333a878e83ea8d96 c2abd7ed6e9c10939 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @caa3b416e2b0092e7) (by decide) (by decide)

theorem c12f9793a97b67a43 : Universal (edge c51988f9c03dcd3d1) 20 :=
  combine_pieces c51988f9c03dcd3d1 cc4135d9009cb13bf cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c392f4e6c11198586) (by exact @c2285942f081c846a) (by decide) (by decide)

def c1acf805cd877da29 : Rule (edge ce444709b7c3e3314) :=
  labelled_rule ce444709b7c3e3314 c4038fb9b25c265fd c2abd7ed6e9c10939 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @caa3b416e2b0092e7) (by decide) (by decide)

def c73c641e68b666d99 : Rule (edge c4a5bd0a4b2d81358) :=
  labelled_rule c4a5bd0a4b2d81358 c23c160a343dda29e c2abd7ed6e9c10939 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @caa3b416e2b0092e7) (by decide) (by decide)

theorem c8733d4bd7e59fd69 : Universal (edge cd570d73b7fbf79c2) 17 :=
  combine_pieces cd570d73b7fbf79c2 c3ee4f0a90ec480f6 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 6 (by exact @c410feed88e155822) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c61be8e25e080e906 : Rule (edge c0562c632031a796a) :=
  labelled_rule c0562c632031a796a c8fd662a5c1127248 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c7a537c25d9cfbdcb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0f27d0a7f504a811 : Rule (edge c1aaa574b100dfde7) :=
  labelled_rule c1aaa574b100dfde7 c333a878e83ea8d96 c71b571141d3a40b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c45ff22856c6dcdde) (by decide) (by decide)

theorem ca4ef9a834b745b63 : Universal (edge c5d81ba48bbcd0f3a) 15 :=
  combine_pieces c5d81ba48bbcd0f3a c215c22f04a64d017 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @ca8b08a2e05be6a5a) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c986b1c23077574b2 : Universal (edge ca49ed4195f423b48) 21 :=
  ScoreSeed.by_scores ([c104ea54a6ee6a15f, c0b6290c593b30f5d] : List (Rule (edge ca49ed4195f423b48))).get 21 9 10 (by decide) c766ae61e6a10f346

theorem cb04f85faf0dedf93 : Universal (edge cba7570fd63d97d81) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cba7570fd63d97d81))).get ([cc90e4b797e27896c] : List (PortOrder.Rule (edge cba7570fd63d97d81))).get 30 15 (by decide) (by decide) (by decide)

theorem c1da0baeda9585247 : Universal (edge cdb49f1b8db16c5fa) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdb49f1b8db16c5fa))).get ([cf78ccb8754a7cbd7] : List (PortOrder.Rule (edge cdb49f1b8db16c5fa))).get 32 16 (by decide) (by decide) (by decide)

theorem c592c6aa3379ff085 : Universal (edge cd9b06b0ae0c77e9f) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd9b06b0ae0c77e9f))).get ([c8c315e81291fc86f] : List (PortOrder.Rule (edge cd9b06b0ae0c77e9f))).get 34 17 (by decide) (by decide) (by decide)

theorem c112872f47560000a : Universal (edge ce489a9509e2157b7) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce489a9509e2157b7))).get ([ca4a7a3a056455039] : List (PortOrder.Rule (edge ce489a9509e2157b7))).get 36 18 (by decide) (by decide) (by decide)

theorem cb321ffe18df2d9a8 : Universal (edge cb37b3b37ec8271bf) 19 :=
  ScoreSeed.by_scores ([c1cb27341cebb9ea9, c6660b7b4b2a2bf54] : List (Rule (edge cb37b3b37ec8271bf))).get 19 9 9 (by decide) c6299ebce1a1b9862

theorem cbdd5d3e2bcaa0e98 : Universal (edge c6b2622e6fa0cb775) 17 :=
  combine_pieces c6b2622e6fa0cb775 c2ccf8d9a4f042fd1 c6468b773a665e5e1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 12 (by exact @c5a4e2cacbd740d04) (by exact @c03d450bccd71e8af) (by decide) (by decide)

theorem cfaf1d16c5a607007 : Universal (edge cc42d32f70003edb3) 16 :=
  combine_pieces cc42d32f70003edb3 c5f2da4e15b509d7d c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c826d99fbd1d1a0e7) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c2e4f5c8549ed7bf9 : Universal (edge c62467d18ede29b65) 17 :=
  combine_pieces c62467d18ede29b65 c0c45fca790d3561d c772767b5d9df8168 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 7 (by exact @c93ef76c701161984) (by exact @ca9238a30d2626be9) (by decide) (by decide)

theorem ced37419bdccd629f : Universal (edge cd03e1e082b9d60de) 16 :=
  combine_pieces cd03e1e082b9d60de cfe84d1ea04da0720 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c137a8c0415131e25) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c9db49d684037b11a : Rule (edge c2749f9959765d67c) :=
  labelled_rule c2749f9959765d67c c75c630e5beeffaf3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c57e6dd7ae91d5a7b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c99d3ba17df981dd7 : Universal (edge cd7e1f0f6a8ccee93) 20 :=
  combine_pieces cd7e1f0f6a8ccee93 cc4135d9009cb13bf ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c392f4e6c11198586) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem c931c77baddb88eb7 : Universal (edge c7774c108142d08fe) 20 :=
  by_window ([c106e41958d9aa0da, c8787440767bb9ed4] : List (Rule (edge c7774c108142d08fe))).get 20 0 10 (by decide) (by decide)

theorem cc164454a4ca5cf1a : Universal (edge c57e9534d0e332c0e) 24 := by
  intro V _ R law room; exact single ccb57d4e93de157c9 R law (by change 24≤_; omega)

theorem c106fb8b3f2944289 : Universal (edge c037fbe53c22ea4e0) 12 :=
  by_window ([caed4cb5c22ccc538, c5b392994973371dc] : List (Rule (edge c037fbe53c22ea4e0))).get 12 0 4 (by decide) (by decide)

theorem c9079bf4e402fbff7 : Universal (edge c5899820cb5795b50) 14 :=
  by_window ([cb47f8f3bd5a7cd9b, ca5ff43a2589cb74f] : List (Rule (edge c5899820cb5795b50))).get 14 0 7 (by decide) (by decide)

theorem c15d5f7294192decc : Universal (edge c7d5e995fb98292e8) 16 :=
  by_window ([c32e6d5a2adc8ab25, ce8b386fb5a78fe03] : List (Rule (edge c7d5e995fb98292e8))).get 16 0 8 (by decide) (by decide)

theorem caff28fc9fcee79c8 : Universal (edge c12c3c2f80be300e2) 19 :=
  by_window ([c945012ed575ff748, ca17249bcc63547dc] : List (Rule (edge c12c3c2f80be300e2))).get 19 0 8 (by decide) (by decide)

theorem c4782502162e74c29 : Universal (edge cafe2efcef4547cd6) 16 :=
  by_window ([cc85930f02c491671, c57dd10f3cce674b3] : List (Rule (edge cafe2efcef4547cd6))).get 16 0 8 (by decide) (by decide)

def c3a7de3b9d5115499 : Rule (edge c463611812f963506) :=
  labelled_rule c463611812f963506 c9a5b65799ab032b7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c5f89ef65dd90426c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4cf696abc5f0c8ec : Universal (edge cec7f2e58bbe3597c) 16 :=
  by_window ([c4a2bcdb5c5c142fd, cf7611cd2018b799b] : List (Rule (edge cec7f2e58bbe3597c))).get 16 0 8 (by decide) (by decide)

theorem ca82a7806c60d3e44 : Universal (edge c80d99b7e96bb0a8d) 12 :=
  LeafCertificates.relabel c80d99b7e96bb0a8d c6200cfaee516edbf ([0, 6, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @cbe6b6a5458f61eef) (by decide)

theorem c385e86f3d0e9a01b : Universal (edge c5e06240f13fb041d) 12 :=
  combine_pieces c5e06240f13fb041d c4d5763c17e694970 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c5d47bae03d533f18) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem cdc66f3ecbaf846e1 : Universal (edge cac12425dd4e63d48) 11 :=
  combine_pieces cac12425dd4e63d48 c6a2a73cc69847c07 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @cd2ff7aa977527d65) (by exact @c66696e2a5746efc7) (by decide) (by decide)

noncomputable def c2e4afad596a4f6e4 : PortOrder.Rule (edge c6bccf61843999a6a) :=
  PortOrder.labelled c6bccf61843999a6a (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c5a3499e888d95d33 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c5a3499e888d95d33 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c763d11eae193e62f) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6bccf61843999a6a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c5a3499e888d95d33 c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb0d35d150fd304c2 : Universal (edge ca9719927765a0d84) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca9719927765a0d84))).get ([c75cb9fa617004257] : List (PortOrder.Rule (edge ca9719927765a0d84))).get 30 15 (by decide) (by decide) (by decide)

theorem c95bbf96991772fc6 : Universal (edge ce8fce7766d129986) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce8fce7766d129986))).get ([c3ccfa8990ad480f7] : List (PortOrder.Rule (edge ce8fce7766d129986))).get 32 16 (by decide) (by decide) (by decide)

theorem c894b1ba42a8e36e0 : Universal (edge cffacfdd805601b8e) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cffacfdd805601b8e))).get ([c872874b45c9a66d2] : List (PortOrder.Rule (edge cffacfdd805601b8e))).get 34 17 (by decide) (by decide) (by decide)

theorem cd70da25190f4ee3d : Universal (edge c1565b4c4e7f97d9b) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1565b4c4e7f97d9b))).get ([c11ac85749479415f] : List (PortOrder.Rule (edge c1565b4c4e7f97d9b))).get 36 18 (by decide) (by decide) (by decide)

theorem cf5451eabacf2786f : Universal (edge ca2ffe1be8f766a2d) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca2ffe1be8f766a2d))).get ([c401de1c9f76e67b8] : List (PortOrder.Rule (edge ca2ffe1be8f766a2d))).get 38 19 (by decide) (by decide) (by decide)

theorem c3fd7f014fe590ea4 : Universal (edge c9a6d463b15ce7919) 22 :=
  combine_pieces c9a6d463b15ce7919 c8e5cb27eda418e17 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c23a0c2ad1adc3052) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c95a67d97a47a3455 : Universal (edge c16ac9ee289d4111a) 22 :=
  combine_pieces c16ac9ee289d4111a c8e5cb27eda418e17 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c23a0c2ad1adc3052) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def c79f41200050e757b : Rule (edge cc3b54071c4477cf9) :=
  labelled_rule cc3b54071c4477cf9 c3e2bf66ed6b41059 cefa23799c5e63e48 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @c0c476df98893d82f) (by decide) (by decide)

def c8c538238aeff1d20 : Rule (edge c91b367358a3b80f4) :=
  labelled_rule c91b367358a3b80f4 c23072a98f7a3a089 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c2a2117d2c49e89a4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c404e2d09bc0b7d18 : Rule (edge c8fcb97eddc4804ef) :=
  labelled_rule c8fcb97eddc4804ef c165ca3705f8644af c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @caa01a22a185e780e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce10d449e457163e9 : Universal (edge c07d00477c1a7133f) 20 :=
  by_window ([cfbdcabb10e14ab46, ce851100d7b04cd91] : List (Rule (edge c07d00477c1a7133f))).get 20 0 10 (by decide) (by decide)

theorem cc13b5072895b2b6b : Universal (edge cbc02c441613ab9bc) 22 :=
  by_window ([c3c1c61debcaca979, cc9b88136a667bd7f] : List (Rule (edge cbc02c441613ab9bc))).get 22 0 10 (by decide) (by decide)

theorem c7d5ebe00a8fe6aec : Universal (edge c231a4d766aae8533) 24 :=
  by_window ([c857cc44644087d2d, c2b697db126b41ad9] : List (Rule (edge c231a4d766aae8533))).get 24 0 12 (by decide) (by decide)

def c7991fb1e49dec9a7 : Rule (edge c4ebc20a1bb261d4b) :=
  labelled_rule c4ebc20a1bb261d4b c610b7f39ce6e06a1 c8e5cb27eda418e17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c23a0c2ad1adc3052) (by decide) (by decide)

theorem cceb7dfdb41b72a7e : Universal (edge cd95e7f62874f972c) 16 :=
  combine_pieces cd95e7f62874f972c c5f2da4e15b509d7d cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c826d99fbd1d1a0e7) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c2d6add2e21b52d8f : Rule (edge c7a7fcf4b5004c588) :=
  labelled_rule c7a7fcf4b5004c588 c8fc51f7eb37c7936 c8e5cb27eda418e17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c23a0c2ad1adc3052) (by decide) (by decide)

theorem cbcd2514398d0678b : Universal (edge c0455eb84f8c9e22b) 23 :=
  combine_pieces c0455eb84f8c9e22b c0c45fca790d3561d c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c93ef76c701161984) (by exact @c1d56350a6516260d) (by decide) (by decide)

def c8a9b0dca8aedfe87 : Rule (edge c268229b1102453a8) :=
  labelled_rule c268229b1102453a8 c0ac2352b3caf5ecb c8e5cb27eda418e17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c23a0c2ad1adc3052) (by decide) (by decide)

def c5075c7e214fc917a : Rule (edge c816c5cb017b4a8cd) :=
  labelled_rule c816c5cb017b4a8cd cf0f933437a962535 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c2a184d9cc095c057) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca5d251e7cd55d644 : Universal (edge c35eb657239a9c84f) 13 :=
  combine_pieces c35eb657239a9c84f cbdae09f5d23f3daf c5e0879868d54599a ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @cff8143666cda583a) (by exact @c2938e228a1d0fad0) (by decide) (by decide)

theorem ca9fc8d573d52ff47 : Universal (edge c0becbeb58a2c1196) 15 :=
  combine_pieces c0becbeb58a2c1196 cb437ef57cee460c9 c5e0879868d54599a ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 3 (by exact @c609b95e552e7cf4d) (by exact @c2938e228a1d0fad0) (by decide) (by decide)

theorem c522d62517433346b : Universal (edge cd30f22a19ceab3a9) 16 :=
  combine_pieces cd30f22a19ceab3a9 cfe84d1ea04da0720 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c137a8c0415131e25) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c78bb7589321a89ad : Universal (edge c364625340dd00cdd) 23 :=
  combine_pieces c364625340dd00cdd ca2bb61f200a52868 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c78fb8be97969d509) (by exact @c1d56350a6516260d) (by decide) (by decide)

def c2eaddd96a3551d77 : Rule (edge c0d3ce386c53cb1bc) :=
  labelled_rule c0d3ce386c53cb1bc c950e2680d78b690a cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c9d484b94889516dd : Universal (edge c2780b3d94671fa19) 22 :=
  combine_pieces c2780b3d94671fa19 c8e5cb27eda418e17 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c23a0c2ad1adc3052) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ccc4fa22c70714c61 : Universal (edge c8ea43cb8f54bcf92) 15 :=
  LeafCertificates.relabel c8ea43cb8f54bcf92 c5a3499e888d95d33 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @c763d11eae193e62f) (by decide)

theorem c92ee5e589be9082c : Universal (edge c0cb2e2f81561dc42) 21 :=
  combine_pieces c0cb2e2f81561dc42 cc4135d9009cb13bf c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c392f4e6c11198586) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem caa5bac0856f4e4b2 : Universal (edge c55201d7b254b1fce) 16 :=
  combine_pieces c55201d7b254b1fce cc4135d9009cb13bf cbfa326a20acdc113 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c392f4e6c11198586) (by exact @c880defba1914d60c) (by decide) (by decide)

theorem cdf4f47c9037379a3 : Universal (edge c9efec711bb2399ff) 17 :=
  combine_pieces c9efec711bb2399ff c3ee4f0a90ec480f6 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 4 (by exact @c410feed88e155822) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cdf8ab0410d534937 : Universal (edge c41256c58263ea931) 15 :=
  combine_pieces c41256c58263ea931 c215c22f04a64d017 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @ca8b08a2e05be6a5a) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem ccb1c5441d4c6006b : Universal (edge c40f27877076ad37a) 16 :=
  LeafCertificates.relabel c40f27877076ad37a c696da4b7337e89d2 ([8, 7, 6, 0, 9, 1, 2, 3, 4, 5, 10, 11, 12]).get false (by decide) (by decide) (by exact @c328ecb98a8233b29) (by decide)

def cc42600576e0154f6 : Rule (edge c274f179ed8e609a4) :=
  labelled_rule c274f179ed8e609a4 cb0d3b64c55de7f69 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c49d383ece40e3d48) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c21ce49c48084a520 : Universal (edge c0cbf37bb8105160c) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0cbf37bb8105160c))).get ([ce24841d36d27e8b5] : List (PortOrder.Rule (edge c0cbf37bb8105160c))).get 30 15 (by decide) (by decide) (by decide)

theorem c780eda918de4d08f : Universal (edge ce201113a58904391) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce201113a58904391))).get ([c043b0fb4f630eb8a] : List (PortOrder.Rule (edge ce201113a58904391))).get 32 16 (by decide) (by decide) (by decide)

theorem cab547fe724af9af2 : Universal (edge c092756cbcc86a6ba) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c092756cbcc86a6ba))).get ([c5ac6ada928a60f89] : List (PortOrder.Rule (edge c092756cbcc86a6ba))).get 34 17 (by decide) (by decide) (by decide)

theorem cf51a3b398154fabc : Universal (edge c9ffe3fc1c6cdd5e5) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9ffe3fc1c6cdd5e5))).get ([c07bd7bba65ca25d0] : List (PortOrder.Rule (edge c9ffe3fc1c6cdd5e5))).get 36 18 (by decide) (by decide) (by decide)

theorem cc3d91f52dc3426ef : Universal (edge c38b867588fc1855d) 22 :=
  combine_pieces c38b867588fc1855d cc4ad592b83dc5504 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    22 7 (by exact @cb6ab2b2e16db4b9f) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c2735cabdc3bfd4cb : Universal (edge c7e393f31fca1f38e) 19 :=
  ScoreSeed.by_scores ([c093b00696bde8e2b, c2fddc992c070c41f] : List (Rule (edge c7e393f31fca1f38e))).get 19 8 9 (by decide) ce0225049be2d7e4d

theorem c595fce30fd13c5d9 : Universal (edge c557b20970e4e8957) 22 :=
  combine_pieces c557b20970e4e8957 cc4ad592b83dc5504 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @cb6ab2b2e16db4b9f) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c4005a893247fa79f : Universal (edge c066bd71c73091c65) 22 :=
  combine_pieces c066bd71c73091c65 cc4ad592b83dc5504 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @cb6ab2b2e16db4b9f) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem c0abccc74a630d516 : Universal (edge cea7eeffc07e6236a) 17 :=
  LeafCertificates.relabel cea7eeffc07e6236a c9a5b65799ab032b7 ([8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c5f89ef65dd90426c) (by decide)

theorem c3a01cb40fe77e2dc : Universal (edge c552f12ec5fb9408e) 16 :=
  by_window ([c6d93f17b21d95929, c980d595c73511161] : List (Rule (edge c552f12ec5fb9408e))).get 16 0 8 (by decide) (by decide)

theorem c06d1832de26645a9 : Universal (edge cf36f87bca8c9d0fe) 18 :=
  combine_pieces cf36f87bca8c9d0fe c34528b204d6d708e c04fdfe0d8ba1e14e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ccd00be39ba661236) (by exact @c96e839ff944710f1) (by decide) (by decide)

theorem c1e83dc01312c963d : Universal (edge c3e8bdbe7bf240bbe) 19 :=
  by_window ([ccd583e2d7d09ba07, c395810d55945eb72] : List (Rule (edge c3e8bdbe7bf240bbe))).get 19 0 8 (by decide) (by decide)

theorem c3c17a9ea529a9a5c : Universal (edge c6beceded906bf7e8) 21 :=
  by_window ([c9ebb3064a964a88d, cdca0763fdda3390c, cca1dc65d31eb5304] : List (Rule (edge c6beceded906bf7e8))).get 21 0 8 (by decide) (by decide)

theorem c46f766591794c767 : Universal (edge c0c8e3f34e95c0edc) 22 :=
  by_window ([c384b47375b089096, c30d9d2e0b1572641] : List (Rule (edge c0c8e3f34e95c0edc))).get 22 0 11 (by decide) (by decide)

theorem c1d26f665e7672b5c : Universal (edge cdad002334b760d87) 19 :=
  combine_pieces cdad002334b760d87 c8d09f03e8ac59138 c772767b5d9df8168 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 7 (by exact @cca6c97a382befc21) (by exact @ca9238a30d2626be9) (by decide) (by decide)

theorem c9739736a71030591 : Universal (edge c200aae1edf8af8ea) 18 :=
  combine_pieces c200aae1edf8af8ea c34528b204d6d708e ccb634812ca521a3a ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ccd00be39ba661236) (by exact @c700c12c42c5dd3c0) (by decide) (by decide)

theorem ce2c40b67415a7a3c : Universal (edge c53b4300778f31b6a) 18 :=
  by_window ([ce07e4c9cedb8ca0a, c30cc7cdb28f422c9] : List (Rule (edge c53b4300778f31b6a))).get 18 0 8 (by decide) (by decide)

theorem c1f40712c6772fc51 : Universal (edge c1c8bbaa1fe7b7347) 20 :=
  by_window ([c7f938678cc500780, c001acccb79a7759e, c19ae39cfccafce7f] : List (Rule (edge c1c8bbaa1fe7b7347))).get 20 0 8 (by decide) (by decide)

theorem c4dabb5335298ffaf : Universal (edge ce871356247470d95) 22 :=
  by_window ([c6f4f301fb6645272, c1321ece5521a2412] : List (Rule (edge ce871356247470d95))).get 22 0 11 (by decide) (by decide)

theorem cab75d883d3eef121 : Universal (edge c6171f2183f1869be) 17 :=
  combine_pieces c6171f2183f1869be ca2bb61f200a52868 c772767b5d9df8168 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 7 (by exact @c78fb8be97969d509) (by exact @ca9238a30d2626be9) (by decide) (by decide)

def c99f50336dcb28d3c : Rule (edge c7b55bc0fca1fa00e) :=
  labelled_rule c7b55bc0fca1fa00e c7331110b06cf446d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c38d4b44808e9de8a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5f801c8acae3b355 : Universal (edge c5deec50cfd77b389) 20 :=
  by_window ([c9ba74ddd09c05491, c914c9b1e526500b8, cbc876e270ee22b8f] : List (Rule (edge c5deec50cfd77b389))).get 20 0 8 (by decide) (by decide)

theorem c06dcc106bdd8e80d : Universal (edge cb777d81dd698c9e0) 20 :=
  combine_pieces cb777d81dd698c9e0 cc4135d9009cb13bf c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c392f4e6c11198586) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

theorem c0a3cd4a1beaf93d4 : Universal (edge ca36eeba79c54e3e2) 15 :=
  LeafCertificates.relabel ca36eeba79c54e3e2 c428ec354c3ea5f8c ([8, 7, 6, 0, 9, 3, 2, 1, 10, 11, 4, 5, 12]).get true (by decide) (by decide) (by exact @c5eab68b0dcaed403) (by decide)

theorem c9af325c30178cec0 : Universal (edge c77cbd54d7135c75b) 17 :=
  combine_pieces c77cbd54d7135c75b c3ee4f0a90ec480f6 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 4 (by exact @c410feed88e155822) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c9d85d4a4bf8e1ee1 : Rule (edge c3254c01fea9b134a) :=
  labelled_rule c3254c01fea9b134a cacaae7f4bf6cbd7a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c519852e2fa6c3590) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c09ff31d65c978ae9 : Universal (edge c02e2edf55db14a82) 15 :=
  combine_pieces c02e2edf55db14a82 c215c22f04a64d017 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @ca8b08a2e05be6a5a) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c7c06612692b008a9 : Universal (edge c69b5e50dc3b6ff13) 22 :=
  PortOrder.by_crossing ([c9171bb6e24c8e541] : List (Rule (edge c69b5e50dc3b6ff13))).get ([c44b12da11634f46f] : List (PortOrder.Rule (edge c69b5e50dc3b6ff13))).get 22 11 (by decide) (by decide) (by decide)

theorem c8e004c9ddefc5753 : Universal (edge c0263fe2e556288ab) 13 :=
  by_window ([ca55f25ab66d968e0, c6aef2e01305a7526] : List (Rule (edge c0263fe2e556288ab))).get 13 0 5 (by decide) (by decide)

theorem cd161c98ff0541823 : Universal (edge c17f902d249816877) 12 :=
  by_window ([c8c9a3770e6113482, c9663100ce2362d5c, ca4ebeffda0264515] : List (Rule (edge c17f902d249816877))).get 12 0 5 (by decide) (by decide)

theorem c1cc0ea64281172ab : Universal (edge c1f0c7ba33858b762) 11 :=
  combine_pieces c1f0c7ba33858b762 c966bfe0e499b883b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @cd5d262464e1d52f1) (by exact @c23283b870e88006f) (by decide) (by decide)

def cf325387ce20ed267 : Rule (edge ccb9016a822db0161) :=
  labelled_rule ccb9016a822db0161 c3e2bf66ed6b41059 c208d5988094fd77a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 19 (by exact @ce785ef0f05a6bdac) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def ca63312db0ea57a97 : Rule (edge cb8fbb2337fa36424) :=
  labelled_rule cb8fbb2337fa36424 c264dddd44e15f2a7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @ca26fd09aa1162071) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb3f2d7af6b3010bd : Universal (edge c50b1b21c009a3d18) 14 :=
  combine_pieces c50b1b21c009a3d18 ca8b6a3cbbdf3cb93 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @ceab3c2c9dd31e21a) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem c3abd5b8e22d93059 : Universal (edge cb55e2b56c7a9a928) 16 :=
  combine_pieces cb55e2b56c7a9a928 c7efa76190f4c6625 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @c107925af39f77ddb) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem cab496b461c94bceb : Universal (edge c06f20d061b36185f) 18 :=
  combine_pieces c06f20d061b36185f c0c45fca790d3561d c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 8 (by exact @c93ef76c701161984) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem cba3aa4958f45b6bb : Universal (edge cb5a3890017a16129) 19 :=
  combine_pieces cb5a3890017a16129 c8d09f03e8ac59138 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 8 (by exact @cca6c97a382befc21) (by exact @cf17b60b9293016ec) (by decide) (by decide)

def cb3a2f4f9deecc84b : Rule (edge c9b82d51d1a8c1da7) :=
  labelled_rule c9b82d51d1a8c1da7 c1f6259425f14fee7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c9a6c4d38a3a91f05) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd397e8d08b0b2a9d : Rule (edge c45e948a770c1d2f0) :=
  labelled_rule c45e948a770c1d2f0 c950e2680d78b690a c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 19 (by exact @c36c912e33654c194) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem c09e78209190ffcf6 : Universal (edge c723b8b6b2b747e55) 18 :=
  combine_pieces c723b8b6b2b747e55 ca2bb61f200a52868 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 8 (by exact @c78fb8be97969d509) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem cd1968cafe545ce22 : Universal (edge cc480862dca1c737a) 14 :=
  combine_pieces cc480862dca1c737a cfe0eaac91aeb3dd8 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @c239fc06f7f34e465) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def cbe999da5446d0ec5 : Rule (edge cff68caf4e578af57) :=
  labelled_rule cff68caf4e578af57 c2fac6a7890a83425 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c8abf71d73edb6d43) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c65d1a57ed548613d : Universal (edge c856ced2b12d0fc55) 16 :=
  combine_pieces c856ced2b12d0fc55 ceda454f7bf93fa49 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 3 (by exact @cf0886c772354fb69) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem cbdb3543622f83441 : Universal (edge c7801c1237d246478) 21 :=
  combine_pieces c7801c1237d246478 cc4135d9009cb13bf c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c392f4e6c11198586) (by exact @cb66b0028285dbbec) (by decide) (by decide)

theorem c1a5530c7da8eee7a : Universal (edge c15733a20fdbb826b) 17 :=
  combine_pieces c15733a20fdbb826b c458979d1229cca63 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 3 (by exact @cef712aba9b3e1779) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def cf8c9b6cd424aebb0 : Rule (edge c4b2aded8ef9f8902) :=
  labelled_rule c4b2aded8ef9f8902 c0b22bc88e1ba554a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c93e3ab89e34b7a2b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5540cd6859ea694b : Universal (edge c0b117ba11e5a5df7) 18 :=
  by_window ([cf9348543b5f16353, c6338fd1b19a0da7d, c1296028b1a27561a] : List (Rule (edge c0b117ba11e5a5df7))).get 18 0 7 (by decide) (by decide)

theorem cc1ab5418d5f8d67e : Universal (edge cca98945906cd9cb6) 11 :=
  combine_pieces cca98945906cd9cb6 c7e84a360dba44b74 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c45a1c6783bf2eedd) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ca53126dab7b7a04d : Rule (edge c89401fd47e462ac2) :=
  labelled_rule c89401fd47e462ac2 c506505ea77394bb5 c748f5362a7e7c7aa ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c7bfb2fa29317ed90) (by decide) (by decide)

theorem c418ed5f68f345f0e : Universal (edge c236cc7fef119623f) 13 :=
  combine_pieces c236cc7fef119623f cdeee31a2fc84d9d5 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @cbffea8e71758e604) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c6039d3bb141cb887 : Universal (edge c1254f76b31c6c99a) 11 :=
  combine_pieces c1254f76b31c6c99a c862a82ef2a048983 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c345d902d63b98035) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c8f798b2e0632b80d : Rule (edge cdae562db2e485a76) :=
  labelled_rule cdae562db2e485a76 c4781a4657d72e7b6 c8e8ff38463e16155 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inr (.inl 9), .inr (.inl 10)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @c2bdc2646647b1eef) (by decide) (by decide)

def c1fbaaa2ed59b31c2 : Rule (edge cdae562db2e485a76) :=
  labelled_rule cdae562db2e485a76 c506505ea77394bb5 cc7ac7804b3d6750c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c2e1eea48865048fd) (by decide) (by decide)

theorem c33cb90bcac9e4c33 : Universal (edge c443847d774b9c841) 15 :=
  combine_pieces c443847d774b9c841 c34ae64f0e0c4b4e4 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @c6b817797a9887728) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cfc113240268e9b30 : Universal (edge cc596a053478aa7bc) 17 :=
  combine_pieces cc596a053478aa7bc c484ab698c40d02d3 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @cf4f7f3ab17c31f95) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ca1de095571b2ad25 : Rule (edge cb7d79537a71dd113) :=
  labelled_rule cb7d79537a71dd113 c23c160a343dda29e cf0cc0ed78b44d55a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c8c97a99b072966ee) (by decide) (by decide)

theorem cfe2985cc5238ff2c : Universal (edge c09e6ce793c3d246a) 14 :=
  combine_pieces c09e6ce793c3d246a c30b6afa63594e680 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @ce5d6659d8fc32e64) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c205b6ffc00bd9f69 : Rule (edge c0ec309e09043e3c6) :=
  labelled_rule c0ec309e09043e3c6 c506505ea77394bb5 c6ff6860c2d07fded ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c30ea96535ebe7a81) (by decide) (by decide)

theorem cc8fc0f6dc59fc11f : Universal (edge c0aa477a8ffb5a27e) 18 :=
  combine_pieces c0aa477a8ffb5a27e c6ff6860c2d07fded c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c30ea96535ebe7a81) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c858640ded0610c00 : Universal (edge ca5c1a7a53ce9f3be) 12 :=
  LeafCertificates.relabel ca5c1a7a53ce9f3be c6200cfaee516edbf ([0, 2, 3, 1, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @cbe6b6a5458f61eef) (by decide)

theorem ca4c4336592fa80e6 : Universal (edge c17e8bf2d775a2c56) 18 :=
  combine_pieces c17e8bf2d775a2c56 c6ff6860c2d07fded c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c30ea96535ebe7a81) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c0162baf81126fbbc : Universal (edge c1ac343faf2a63cb1) 18 :=
  combine_pieces c1ac343faf2a63cb1 c6ff6860c2d07fded c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c30ea96535ebe7a81) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cfaeb4282bca37ede : Universal (edge cdcf27d5caa04c7b9) 18 :=
  combine_pieces cdcf27d5caa04c7b9 c6ff6860c2d07fded c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c30ea96535ebe7a81) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c63a9496c251ee276 : Universal (edge c6846cc26c550c46c) 18 :=
  combine_pieces c6846cc26c550c46c c6ff6860c2d07fded c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c30ea96535ebe7a81) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem ce4f9e5172ad02082 : Universal (edge c2dff1cb8860a39ff) 13 :=
  combine_pieces c2dff1cb8860a39ff c5911d5864bf73737 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 1 (by exact @cd3fe73de6fd3feb5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cd1ba6f5a3397c03f : Rule (edge c8274495e29ecdcee) :=
  labelled_rule c8274495e29ecdcee c23e8fc911a043480 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 9, .inl 10]).get
    15 3 (by exact @ce26a07cd1d5cb346) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c8442477c59b9fb08 : Universal (edge cc836655ead792094) 15 :=
  LeafCertificates.relabel cc836655ead792094 c52009381924594f7 ([5, 6, 0, 1, 2, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @c69b284b4f4a2ff04) (by decide)

theorem c162db06eab05943a : Universal (edge c602132d6004cb7e8) 11 :=
  combine_pieces c602132d6004cb7e8 c5779427ccc893a84 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c37a0065287eaaa9c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cb0dd22115f16bf25 : Universal (edge cd4f23b6cb43ac3c8) 18 :=
  LeafCertificates.relabel cd4f23b6cb43ac3c8 c6ff6860c2d07fded ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c30ea96535ebe7a81) (by decide)

theorem cc7958e23c4a936c2 : Universal (edge c6a6e5c2f77faf316) 9 :=
  combine_pieces c6a6e5c2f77faf316 c3977dcc43dce80e1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @ce936bd4adad02a2d) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c07dfa5133c891df7 : Rule (edge c2215c5544dec5b99) :=
  labelled_rule c2215c5544dec5b99 c23e8fc911a043480 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inr (.inl 0)]).get
    15 1 (by exact @ce26a07cd1d5cb346) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf34d1c3caeb8852a : Rule (edge c4970ec672f567328) :=
  labelled_rule c4970ec672f567328 c23e8fc911a043480 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    15 0 (by exact @ce26a07cd1d5cb346) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c127f36bd32948ba9 : Universal (edge cf5c54c5ec6446504) 16 :=
  ScoreSeed.by_scores ([c15014966c7fbb6b3, c4c99cfb649b3aa8f] : List (Rule (edge cf5c54c5ec6446504))).get 16 3 10 (by decide) c7f2fe0d1107cd56f

theorem c1496ac83c108dd0f : Universal (edge c2af42835ebdaea6d) 17 :=
  LeafCertificates.relabel c2af42835ebdaea6d c531d34c058351c05 ([5, 6, 0, 1, 2, 3, 4, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c90437bb6ea41af9d) (by decide)

def c4ec9ae9ca391b72a : Rule (edge cf5a7b73e36b17cf4) :=
  labelled_rule cf5a7b73e36b17cf4 c23e8fc911a043480 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 9, .inl 10, .inr (.inl 3), .inr (.inl 4)]).get
    15 5 (by exact @ce26a07cd1d5cb346) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c8ef569c529d9afcf : Universal (edge c86072e839257940e) 15 :=
  LeafCertificates.relabel c86072e839257940e c2a0324987ab9f168 ([5, 6, 0, 1, 2, 3, 4, 7, 8, 9]).get false (by decide) (by decide) (by exact @c4bec72991a7552fa) (by decide)

def cfab0d82ba2a77946 : Rule (edge c17e6b90df7116276) :=
  labelled_rule c17e6b90df7116276 c506505ea77394bb5 c73173a00077b5e25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ca2b4c4bd533aa862) (by decide) (by decide)

theorem c3ec97cb8334db1ed : Universal (edge c4852a6818746e37b) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4852a6818746e37b))).get ([cf8fc81de0c0e45cd] : List (PortOrder.Rule (edge c4852a6818746e37b))).get 30 15 (by decide) (by decide) (by decide)

theorem c8cce2db16b491aa0 : Universal (edge cdbfc372257078bf0) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdbfc372257078bf0))).get ([ccd1efb0405984a38] : List (PortOrder.Rule (edge cdbfc372257078bf0))).get 32 16 (by decide) (by decide) (by decide)

theorem c8ed9d0f31b4f2e84 : Universal (edge caf303588d1f6306b) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge caf303588d1f6306b))).get ([cb46ff30971cc9351] : List (PortOrder.Rule (edge caf303588d1f6306b))).get 34 17 (by decide) (by decide) (by decide)

theorem c897e768630f504cb : Universal (edge c462b5d0452a054ca) 17 :=
  combine_pieces c462b5d0452a054ca c7f26bb9220e70106 c1837c99865270442 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c5e44961ea6a3544a) (by decide) (by decide)

def c569d70371b52e995 : Rule (edge ca1e80512c196b767) :=
  labelled_rule ca1e80512c196b767 c333a878e83ea8d96 ca4a2eeb8c5efa850 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c2a4515b7feefebb4) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

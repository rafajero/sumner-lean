import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c17ad16c568288b29 : Universal (edge ca50358152181b921) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca50358152181b921))).get ([c3cde1b8ed64073e4] : List (PortOrder.Rule (edge ca50358152181b921))).get 34 17 (by decide) (by decide) (by decide)

theorem c3a109b1a0a99b256 : Universal (edge cc74847346cb5a408) 36 :=
  ScoreSeed.by_scores ([c4cd685e5daaf38b9, c387a5e462d8c6848, c6d96380a54fb8d9f] : List (Rule (edge cc74847346cb5a408))).get 36 17 19 (by decide) cd9f18c753d3c74ee

theorem c66d6af724a1ed553 : Universal (edge c190c0b3668904028) 38 :=
  ScoreSeed.by_scores ([cc5e2427ef02d73c5, c0cde49ab1d98a359, cc893eebf7d14eeaf] : List (Rule (edge c190c0b3668904028))).get 38 18 19 (by decide) cfabd23d6c28b5049

theorem s0r1t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cb56c97521c119048 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c36561abdc840429b) (by decide)

theorem s0r2t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c85f7018ad45943f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ce7f07ae78df92fbf) (by decide)

theorem s0r3t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c91080fc8515bc4d8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c240768596727c1b5) (by decide)

theorem s0r4t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c6c15d6f3dc24d823 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c09b4672d66504c6b) (by decide)

theorem cc75890abd4f4577d : Universal (edge cd6eab29d18b0e82a) 39 :=
  ScoreSeed.by_scores ([cc06387842f5332a6, c51d53b53b5e4cc8f, c59a81b041efcfd2d, cf44b20564804180d] : List (Rule (edge cd6eab29d18b0e82a))).get 39 18 19 (by decide) c4bffeeb9fe35dc63

theorem cfc942d5099a9487b : Universal (edge c0e036d733df9634f) 28 :=
  combine_pieces c0e036d733df9634f c69fb38d1ea3da110 c64c3b569669177af ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 16 (by exact @c3c352c3bc19db501) (by exact @ce0210bc8b73c4767) (by decide) (by decide)

theorem s0r0t1 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cae54b5c3108f6363 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c025a9b04aa66db33) (by decide)

theorem s0r1t1 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c83a0c51bf1afa694 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca1daf31cb1e5db98) (by decide)

theorem s0r2t1 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c3b86caad46a1a2ca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c055a6def1cf0d55c) (by decide)

theorem s0r3t1 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 3 1) 37 :=
  SingleCatalog.placed _ cb003bf7cb1710f54 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c2701b2654186a89d) (by decide)

def c859fd0039cbbaf21 : Rule (edge c96fdc459974ec947) :=
  labelled_rule c96fdc459974ec947 c26949ca8ed1d4098 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    21 0 (by exact @c6f8c936c7aa41e46) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc728bb51a11d9a84 : Rule (edge c96fdc459974ec947) :=
  labelled_rule c96fdc459974ec947 c506505ea77394bb5 c9848266894b4a806 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c6aca7d363b02b879) (by decide) (by decide)

theorem s0r0t2 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c9fa57db209e5a1d9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf2f1741ab9a5f29d) (by decide)

theorem s0r1t2 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c741624b7f30f64c0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cf4645282afca8375) (by decide)

theorem s0r2t2 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c8105f191ed34f140 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cae4f80013e1558f8) (by decide)

theorem s0r0t3 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c79a0ae21c31226f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @ceac8c15225167548) (by decide)

theorem c520db22a1faf38c6 : Universal (edge cdf84bd73fa936e43) 14 :=
  by_window ([cf97d23ce50c8aa78, c19b4dd5c12025f72, ce58ad745700eb47f] : List (Rule (edge cdf84bd73fa936e43))).get 14 7 0 (by decide) (by decide)

def ca5716b61146723f7 : Rule (edge c6feb1fcea8047560) :=
  labelled_rule c6feb1fcea8047560 cdc41437be20fe2d7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @cb3dae67097672aa2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c55464d6b72db9f5a : Rule (edge c7ecf5887b2cac1c7) :=
  labelled_rule c7ecf5887b2cac1c7 cdc41437be20fe2d7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11]).get
    17 0 (by exact @cb3dae67097672aa2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c320a134d03cc1e84 : Rule (edge c4ad7455594b7c4a7) :=
  labelled_rule c4ad7455594b7c4a7 c506505ea77394bb5 c9300a5770e867702 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c01b208840b674dd5) (by decide) (by decide)

theorem ca04ed987859690cd : Universal (edge c5b851636421214b4) 16 :=
  by_window ([c4f4b2af4ff7d2931, cf39627873cc00267, ccf4528e3390c3616] : List (Rule (edge c5b851636421214b4))).get 16 8 0 (by decide) (by decide)

def c5cf06a8efd447432 : Rule (edge c7d3857fcdc4f97c9) :=
  labelled_rule c7d3857fcdc4f97c9 c506505ea77394bb5 c534fd792b6a6c20a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c3638cf5bd68ca2e4) (by decide) (by decide)

def c77aff158352b0610 : Rule (edge c67d9cdfeeb78e07d) :=
  labelled_rule c67d9cdfeeb78e07d c7440a67a44f0f4ef c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @c0690f36eb6c819b3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6947c6e5120605b4 : Rule (edge c289115be5e124671) :=
  labelled_rule c289115be5e124671 c506505ea77394bb5 cc2e8579b4ba3efb7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c057d4ffbd9998a5b) (by decide) (by decide)

def c13a1c2a3a65b1542 : Rule (edge c237c5c429f5d6b3f) :=
  labelled_rule c237c5c429f5d6b3f c506505ea77394bb5 cfa5a357789f8d892 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c18c4e23eecc41339) (by decide) (by decide)

def c19535d5b2c58486c : Rule (edge cc0bb463999ecb45a) :=
  labelled_rule cc0bb463999ecb45a c506505ea77394bb5 c44e7b850c17ea16c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c78153a4767e227ec) (by decide) (by decide)

def c9fef1678928f6461 : Rule (edge c10f6ce0147858200) :=
  labelled_rule c10f6ce0147858200 c333a878e83ea8d96 c208fd5b5deef6aa4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cdb12a69a0011b947) (by decide) (by decide)

def c218267d14f45f5e7 : Rule (edge ce751b71358eb1230) :=
  labelled_rule ce751b71358eb1230 c318e866e782d32cc c208fd5b5deef6aa4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cdb12a69a0011b947) (by decide) (by decide)

def c5ae7278adadf662d : Rule (edge c203dcdafc44b9997) :=
  labelled_rule c203dcdafc44b9997 c4781a4657d72e7b6 c208fd5b5deef6aa4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @cdb12a69a0011b947) (by decide) (by decide)

def ce95808c4cb12462c : Rule (edge cb75e4d8c0783277f) :=
  labelled_rule cb75e4d8c0783277f c506505ea77394bb5 c208fd5b5deef6aa4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cdb12a69a0011b947) (by decide) (by decide)

def c39b5ad83ac98fff5 : Rule (edge c52965a2face6450a) :=
  labelled_rule c52965a2face6450a c333a878e83ea8d96 c9bc9c3ee3b7f2b4a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c7da1f8e5c47519d4) (by decide) (by decide)

def c747a7f8662e4c7d6 : Rule (edge c8cc37b33615591f9) :=
  labelled_rule c8cc37b33615591f9 c318e866e782d32cc c9bc9c3ee3b7f2b4a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c7da1f8e5c47519d4) (by decide) (by decide)

def c41aea57e926d1ce8 : Rule (edge ccf360c4611c0d2b6) :=
  labelled_rule ccf360c4611c0d2b6 c4781a4657d72e7b6 c9bc9c3ee3b7f2b4a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c7da1f8e5c47519d4) (by decide) (by decide)

theorem ce21104a8259b9205 : Universal (edge cf3826f9c199368d0) 13 :=
  combine_pieces cf3826f9c199368d0 c937735e6e34104cc c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    13 1 (by exact @c1ef98cf7a3707ad6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5ad2dcf3bd517889 : Universal (edge ca31b558eacfa46cb) 22 :=
  ScoreSeed.by_scores ([cfdb54dce81b67dff, cfbc07f7ebdf856ea, c47338d2c085624bb, c032f3dc4811fea30] : List (Rule (edge ca31b558eacfa46cb))).get 22 10 11 (by decide) c8a829bf25c9d48ef

def cb7f61f54470f5c8d : Rule (edge c9b6e1bec90c9c87f) :=
  labelled_rule c9b6e1bec90c9c87f c333a878e83ea8d96 cbf0a57286ac99aa4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @ca3a159370f4ec72a) (by decide) (by decide)

theorem c1718831b5111bb02 : Universal (edge cae17a67a6dc1edd0) 16 :=
  combine_pieces cae17a67a6dc1edd0 cd2168987b331593a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    16 2 (by exact @ca4ef6e1c3bfe1dfd) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cb3ac6f14275f3ee2 : Universal (edge cdc668c0c3d596241) 16 :=
  combine_pieces cdc668c0c3d596241 cd2168987b331593a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @ca4ef6e1c3bfe1dfd) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s3tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s3coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c9cf4c5c71e9cc0c3))) (p:=8) (edge c2658c7c529017485) {0} 3 ⟨s3labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge c2658c7c529017485) {0} (by exact @cbe104e435567be6e)
    (by omega) (by decide) (fun h => by exact @s3pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def cc2480750070bdc82 : Rule (edge cce68eaa859e5a545) :=
  labelled_rule cce68eaa859e5a545 c506505ea77394bb5 ced97795a3f6dc122 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cf9b3346b7b9b3ef6) (by decide) (by decide)

def c6f67eff5559d3092 : Rule (edge c5d714b0abc185f45) :=
  labelled_rule c5d714b0abc185f45 c506505ea77394bb5 c26e0f4fdc17675c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c922c26faf3b3b0e6) (by decide) (by decide)

theorem cb27ab8c8ddcd1723 : Universal (edge c53340658fbe95e10) 26 :=
  by_window ([c8142be03c88730c4, c502a82273ec9f1c7, c3b0d6ba31a97b96b] : List (Rule (edge c53340658fbe95e10))).get 26 0 13 (by decide) (by decide)

theorem c51e332474b764234 : Universal (edge cbdc88c11698f3ac5) 17 :=
  by_window ([c11cf99b3e286ab20, cd9238be7d7a82c72] : List (Rule (edge cbdc88c11698f3ac5))).get 17 0 8 (by decide) (by decide)

theorem c8d9af814dbc4882a : Universal (edge c79a76a240532e7f7) 19 :=
  LeafCertificates.relabel c79a76a240532e7f7 c2658c7c529017485 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cbe104e435567be6e) (by decide)

def c9adb0ce60385f588 : Rule (edge cc53918ef55ab3b09) :=
  labelled_rule cc53918ef55ab3b09 c50857cf2f06a29f1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @c3aa0fe57ca67fa79) (by exact @c23283b870e88006f) (by decide) (by decide)

def cb84c69d59be87d07 : Rule (edge cc53918ef55ab3b09) :=
  labelled_rule cc53918ef55ab3b09 c318e866e782d32cc c9da612cf2d1daec7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 12)]).get
    2 19 (by exact @cdc2b1b079392c4a9) (by exact @c5dbbb2efe999d6d5) (by decide) (by decide)

theorem c013a627af7d39410 : Universal (edge c686d776aa7ce9651) 19 :=
  ScoreSeed.by_scores ([cae6edf05d8a90719, c625cb4f4739e0b3a, c350deaafc2eeb4f0, c14fb50b2dfbb26c0, c008b7b66ae78ca4d] : List (Rule (edge c686d776aa7ce9651))).get 19 8 10 (by decide) c26e62ef9b2e98386

def cd4e4687e1482b023 : Rule (edge c23fa343234a586ef) :=
  labelled_rule c23fa343234a586ef c333a878e83ea8d96 cba1bb0042c0ee987 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @ca4106b21a18b25c4) (by decide) (by decide)

def cc326e5046b3778bb : Rule (edge c63b63f5114f0fa76) :=
  labelled_rule c63b63f5114f0fa76 c318e866e782d32cc cba1bb0042c0ee987 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @ca4106b21a18b25c4) (by decide) (by decide)

def cfd4b3e89bef00ca2 : Rule (edge c63b63f5114f0fa76) :=
  labelled_rule c63b63f5114f0fa76 cbfaf5eff64b7d74d c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3)]).get
    14 4 (by exact @c29e5ce89205ca951) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c6fba5a380613c653 : Rule (edge c63b63f5114f0fa76) :=
  labelled_rule c63b63f5114f0fa76 c506505ea77394bb5 c37278ff69f9b991e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce940c89cb934d0f9) (by decide) (by decide)

theorem c18a7a8cc4bebcf4f : Universal (edge c801034137f2e54f9) 26 :=
  by_window ([c3d269cd0c2c3692d, cdf90edd84deec01f] : List (Rule (edge c801034137f2e54f9))).get 26 0 10 (by decide) (by decide)

def c581650e7935455f0 : Rule (edge c269d36499d68ad80) :=
  labelled_rule c269d36499d68ad80 c4038fb9b25c265fd cb5c492fb611ea861 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c396fb74f3256d0c3) (by decide) (by decide)

theorem c17ee3fffe1e74f7b : Universal (edge c24e01f24fd6dc593) 30 :=
  by_window ([c6cd6fb46dff02056, c8e6b776ff5a90535] : List (Rule (edge c24e01f24fd6dc593))).get 30 0 13 (by decide) (by decide)

theorem cb75a92c24be42548 : Universal (edge cd1f29d68afcdc436) 32 :=
  by_window ([c379ea17452087662, cc912484d2f2c5adc] : List (Rule (edge cd1f29d68afcdc436))).get 32 0 13 (by decide) (by decide)

def c4aade72b9d79266f : Rule (edge c62d073e62b193a3f) :=
  labelled_rule c62d073e62b193a3f c506505ea77394bb5 c4f0a0029d13d2941 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ccbc65c88d509ea69) (by decide) (by decide)

theorem c19a3bd909ecd62d5 : Universal (edge ce006ca23d9dc8f9f) 18 :=
  combine_pieces ce006ca23d9dc8f9f c5b6959940f20ea2a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c4b8bf982d73145d3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c80b50b568d6c1c9b : Universal (edge c2e96e440e9cebc74) 18 :=
  combine_pieces c2e96e440e9cebc74 c5b6959940f20ea2a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c4b8bf982d73145d3) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c614a77a8f99b0148 : Universal (edge c054c3c7f2f9a5b3e) 18 :=
  combine_pieces c054c3c7f2f9a5b3e c5b6959940f20ea2a c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c4b8bf982d73145d3) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c4eb0bba6e310b407 : Universal (edge c0ee03934bdf05978) 18 :=
  combine_pieces c0ee03934bdf05978 c5b6959940f20ea2a c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c4b8bf982d73145d3) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c2b9a37a993113a06 : Rule (edge cc3f6d0ec64316576) :=
  labelled_rule cc3f6d0ec64316576 c313279f6d6e25b93 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @ce314c87039b0afdf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb967951c2b242eb0 : Universal (edge cf52e5ef3b1ee2c17) 14 :=
  by_window ([caaaa56489029066c, cca606cd50966ccf6, cdd97b579dc26d876] : List (Rule (edge cf52e5ef3b1ee2c17))).get 14 0 6 (by decide) (by decide)

def c5aed5b16386b1495 : Rule (edge cd6fb8952e465ed71) :=
  labelled_rule cd6fb8952e465ed71 cb7d47a932e04f21e c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c113a8ca3373e5f89) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca0f4e51834aec046 : Universal (edge c46321daa037d31b8) 15 :=
  by_window ([cceeea4e299992f30, cead70df186780604] : List (Rule (edge c46321daa037d31b8))).get 15 0 7 (by decide) (by decide)

def ce9f9d311ad6d93a0 : Rule (edge cc3f6d0ec64316576) :=
  labelled_rule cc3f6d0ec64316576 c318e866e782d32cc c5b6959940f20ea2a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c4b8bf982d73145d3) (by decide) (by decide)

theorem c5d053110960ae2e8 : Universal (edge cfa47746d72b8ad08) 16 :=
  by_window ([ca791fd8101d1d829, cc10ebc660421f378] : List (Rule (edge cfa47746d72b8ad08))).get 16 0 8 (by decide) (by decide)

theorem cb8824d394dcae1d3 : Universal (edge c60bb6e84eaa0addb) 33 :=
  by_window ([ccbb5df0d9ab27894, c53deb901ec686bd4] : List (Rule (edge c60bb6e84eaa0addb))).get 33 4 13 (by decide) (by decide)

theorem c87444b5e0c0d96d2 : Universal (edge c1a00d78a2db6f17b) 18 :=
  combine_pieces c1a00d78a2db6f17b c5b6959940f20ea2a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c4b8bf982d73145d3) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c9548836ce217f4e8 : Rule (edge c0063e642775367d3) :=
  labelled_rule c0063e642775367d3 c506505ea77394bb5 cc9d0cb8a54c65b00 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd83d24d7a2c84f66) (by decide) (by decide)

theorem c2a426c47c704ea04 : Universal (edge c2c9e3bc804538b83) 20 :=
  by_window ([c82056f0657e40514, c5d5f694851387dbf, c3fb6a0ee56e72f1f, c5829584a0d3635d5] : List (Rule (edge c2c9e3bc804538b83))).get 20 0 10 (by decide) (by decide)

theorem cb85dbfc00f9540bc : Universal (edge caa810bd72bf2f8d9) 22 :=
  by_window ([c4a21dc820afdc935, ca91e9f04afdb2c46, c59ad3e9c98e83d1d, cbbe349ef51240058] : List (Rule (edge caa810bd72bf2f8d9))).get 22 0 11 (by decide) (by decide)

def ccb44937c1eeae306 : Rule (edge caf24061aaf4b631a) :=
  labelled_rule caf24061aaf4b631a c64aa4d915859d2c8 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4)]).get
    19 5 (by exact @c74329eb6f914118a) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cb26d92e7ed5b4bef : Universal (edge c95db5e0185c2200b) 12 :=
  by_window ([c88590fc8171099ab, ceede44c5f2b5b1be, ccc78bfb98d574442] : List (Rule (edge c95db5e0185c2200b))).get 12 0 6 (by decide) (by decide)

def c260a4d0e6f5a5ece : Rule (edge c499aeb685a75b23e) :=
  labelled_rule c499aeb685a75b23e c506505ea77394bb5 cd52af4cdd91460e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c89adb0df30b7fffe) (by decide) (by decide)

theorem c32a3ac15e592ecd0 : Universal (edge c20517e386eb6972d) 26 :=
  by_window ([cb3fba547e3fd8a54, c8df52fd8fcb794cf] : List (Rule (edge c20517e386eb6972d))).get 26 0 13 (by decide) (by decide)

theorem ca8f1f026dd009040 : Universal (edge c37596ef27bac9591) 28 :=
  by_window ([c4158b22ae9725948, c0846073f53dbf6d4] : List (Rule (edge c37596ef27bac9591))).get 28 0 13 (by decide) (by decide)

theorem c5c9bbebfab81b36d : Universal (edge c0c59805b8fe1411d) 30 :=
  by_window ([c0c4c74b2d7f44698, c09319be51a90ea9b] : List (Rule (edge c0c59805b8fe1411d))).get 30 0 13 (by decide) (by decide)

theorem cc933f48c429ae6cf : Universal (edge cd78db94fea1a59e7) 32 :=
  by_window ([cc596cdd32b1ebe59, cf830484a556df8a2] : List (Rule (edge cd78db94fea1a59e7))).get 32 0 13 (by decide) (by decide)

theorem ccc0a258e16ea8d50 : Universal (edge c1c2df4e77f9085c2) 34 :=
  by_window ([c7a83798edf9b159c, ccd3d5e24bbd7d91a] : List (Rule (edge c1c2df4e77f9085c2))).get 34 0 13 (by decide) (by decide)

theorem c157268363f3392fd : Universal (edge ca3322ddf9a521679) 31 :=
  by_window ([ca685cfd3ae4dd0e2, c16f70c45a5605a86] : List (Rule (edge ca3322ddf9a521679))).get 31 3 13 (by decide) (by decide)

theorem c749a335a2af3ee82 : Universal (edge cca7317c7609d3f9a) 28 :=
  by_window ([c861600244fd3676d, c24520df74b9dab72] : List (Rule (edge cca7317c7609d3f9a))).get 28 0 13 (by decide) (by decide)

theorem cdae420c8599665fa : Universal (edge c4e4e0a1e03da7379) 30 :=
  by_window ([c28f6313099a39e00, c184a5cfb3e6f631e] : List (Rule (edge c4e4e0a1e03da7379))).get 30 0 13 (by decide) (by decide)

theorem ca8c284d51f3accf1 : Universal (edge c6a11eff38a189cb9) 32 :=
  by_window ([cb802c7545beedceb, c72df585257507deb] : List (Rule (edge c6a11eff38a189cb9))).get 32 0 13 (by decide) (by decide)

theorem c0a37834192ec02cb : Universal (edge c95f282e37bf27434) 34 :=
  by_window ([ccee80c7989dcb7a4, c91aadbf66139ba6a] : List (Rule (edge c95f282e37bf27434))).get 34 0 13 (by decide) (by decide)

theorem c7f6189414f511e63 : Universal (edge c05eed4704eca4655) 36 :=
  by_window ([c7df2ac0b721747af, cae91ac3f58d854f6] : List (Rule (edge c05eed4704eca4655))).get 36 0 13 (by decide) (by decide)

theorem c41051189394fb2ee : Universal (edge c8ee1b251b136af15) 38 :=
  by_window ([c4e8ef1093ec533c3, cce404dc8996b1df4] : List (Rule (edge c8ee1b251b136af15))).get 38 0 13 (by decide) (by decide)

theorem cd4c8ea67966236c6 : Universal (edge ced6eb7352d75cc33) 18 :=
  by_window ([c9f157b2ade240cc2, c46a32393bf130cb6, c4a28fec18387fbce, c4a4187848196a90e] : List (Rule (edge ced6eb7352d75cc33))).get 18 0 8 (by decide) (by decide)

theorem c4a48dd315fde22db : Universal (edge cacd85bb0b8b486dc) 35 :=
  by_window ([cda3a3195220e61dd, cdb397b5e8567e565] : List (Rule (edge cacd85bb0b8b486dc))).get 35 12 0 (by decide) (by decide)

theorem c4ca831ab76e77f37 : Universal (edge c83ac70284df2525c) 22 :=
  by_window ([c66c905517a751eff, cf85ed8ab1408a4fc, c79548fdcceee35fe] : List (Rule (edge c83ac70284df2525c))).get 22 7 0 (by decide) (by decide)

theorem c9f67b20c7b414ba0 : Universal (edge c11015b07ac8e15b6) 31 :=
  by_window ([c5b9c50342d5681da, cd4b0fa52bda890f7] : List (Rule (edge c11015b07ac8e15b6))).get 31 3 13 (by decide) (by decide)

theorem c38f92ac5b25303e5 : Universal (edge caa1a5272e3e1e791) 33 :=
  by_window ([c48b64e7c2b8406f4, cad191645a8698958] : List (Rule (edge caa1a5272e3e1e791))).get 33 4 13 (by decide) (by decide)

theorem cef2b5b969270e27d : Universal (edge c1e9ea36f37ef6f71) 35 :=
  by_window ([cecb056360f5d4efb, c26bc71e343e9518c] : List (Rule (edge c1e9ea36f37ef6f71))).get 35 5 13 (by decide) (by decide)

theorem c5a98d913a4c3ec1a : Universal (edge c21476f6ec949543e) 33 :=
  by_window ([cdf24e9f6587de600, cf21ce97c827d3026] : List (Rule (edge c21476f6ec949543e))).get 33 3 13 (by decide) (by decide)

theorem c0356342f4b6dd56b : Universal (edge ccc97d45b318aab76) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccc97d45b318aab76))).get ([cb049d69b37f5dd31, cc32d69cf44068235] : List (PortOrder.Rule (edge ccc97d45b318aab76))).get 41 20 (by decide) (by decide) (by decide)

theorem s9r4t1 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 4 1) 39 :=
  SingleCatalog.placed _ c2191cce1977f4a66 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd723cb533ee20899) (by decide)

theorem ccd996646cabe4c4b : Universal (edge cdc72c5d2f5cf6419) 20 :=
  ScoreSeed.by_scores ([c0985b124521bc775, c17b3fff311105da5] : List (Rule (edge cdc72c5d2f5cf6419))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge cdc72c5d2f5cf6419) (E:=edge ca35a5e3ba66b7f56) (by decide) cd8b768da1c6c4bb5 (by decide))

theorem s12tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s12coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 2 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9bf4c81222ac0f5a)) (p:=2) (edge c45e22c9961d0b44b) {1} 3 ⟨s12labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c45e22c9961d0b44b) {1} (by exact @c39c344a968c4b3bc)
    (by omega) (by decide) (fun h => by exact @s12pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def cd98e6ca0e38bfdee : Rule (edge c1355ea1408863d94) :=
  labelled_rule c1355ea1408863d94 c333a878e83ea8d96 c6a813629ee11dfd2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c24053b62b5b1e35c) (by decide) (by decide)

theorem c43a9dc3c2f0038bf : Universal (edge c1bb1145945f7a8e8) 22 :=
  by_window ([c483ac8fea8a37c66, c4e7ecd0b1da73c45] : List (Rule (edge c1bb1145945f7a8e8))).get 22 0 11 (by decide) (by decide)

theorem c11a0fc987dbad11d : Universal (edge cdb988f8beddd5e25) 18 :=
  by_window ([c28326f911d65b3c0, cf47a43232d3ac7bb, cd09fb2b21dbd6d7a] : List (Rule (edge cdb988f8beddd5e25))).get 18 0 7 (by decide) (by decide)

def c61635dfe3a18c239 : Rule (edge cd245ad400ab06fbf) :=
  labelled_rule cd245ad400ab06fbf c506505ea77394bb5 c2cd775c37af3ca67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5cbcdbc5ea56e945) (by decide) (by decide)

def c8833a4ff0889c135 : Rule (edge c78b721f47b808145) :=
  labelled_rule c78b721f47b808145 c23c160a343dda29e c45e22c9961d0b44b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c39c344a968c4b3bc) (by decide) (by decide)

def cc69147a1151cce5b : Rule (edge c46135fe1b943745f) :=
  labelled_rule c46135fe1b943745f c333a878e83ea8d96 c53ceb4532f408bd7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    3 22 (by exact @c23283b870e88006f) (by exact @c81943868d5939d9e) (by decide) (by decide)

def c23d9f229d4c9ae8b : Rule (edge c46135fe1b943745f) :=
  labelled_rule c46135fe1b943745f c610b7f39ce6e06a1 c45e22c9961d0b44b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c39c344a968c4b3bc) (by decide) (by decide)

def ca04a530001c09025 : Rule (edge c7cea9db0cbf49de0) :=
  labelled_rule c7cea9db0cbf49de0 c506505ea77394bb5 ce8159cb040556ba7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cd98172d93b0e58ff) (by decide) (by decide)

theorem cea0161a032556c6e : Universal (edge c7aebc125ff4e032c) 20 :=
  combine_pieces c7aebc125ff4e032c c45e22c9961d0b44b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c39c344a968c4b3bc) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c57e02ff04dd13695 : Rule (edge c34041b5c87bba4f3) :=
  labelled_rule c34041b5c87bba4f3 c318e866e782d32cc c905f27c27605b867 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c0c9281bdd9e00576) (by decide) (by decide)

def c43b1fd665e3b04fd : Rule (edge cbcb28e16ea13111a) :=
  labelled_rule cbcb28e16ea13111a c333a878e83ea8d96 c905f27c27605b867 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c0c9281bdd9e00576) (by decide) (by decide)

theorem c4c8cf76a860d3a2c : Universal (edge c23007f2e61b168c1) 21 :=
  by_window ([ca5be497d62ee5c5d, c907cb042ca984033, c497556dc8bac7b7e] : List (Rule (edge c23007f2e61b168c1))).get 21 0 10 (by decide) (by decide)

theorem c09b18a6e3be2c144 : Universal (edge cf365597b7fee12d8) 33 :=
  PortOrder.by_crossing ([ca11f4eb86899760b] : List (Rule (edge cf365597b7fee12d8))).get ([cfdf740bf8e8472e4, c2199ed0868d6a7a5] : List (PortOrder.Rule (edge cf365597b7fee12d8))).get 33 16 (by decide) (by decide) (by decide)

theorem s13tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s13coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9bf4c81222ac0f5a)) (p:=6) (edge c45e22c9961d0b44b) {1} 3 ⟨s13labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c45e22c9961d0b44b) {1} (by exact @c39c344a968c4b3bc)
    (by omega) (by decide) (fun h => by exact @s13pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s14tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s14coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9bf4c81222ac0f5a)) (p:=10) (edge c45e22c9961d0b44b) {1} 3 ⟨s14labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c45e22c9961d0b44b) {1} (by exact @c39c344a968c4b3bc)
    (by omega) (by decide) (fun h => by exact @s14pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s15tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s15coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c7738d53ab22aa331)) (p:=10) (edge c1c3430e0d6e6d3a9) {1} 3 ⟨s15labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c1c3430e0d6e6d3a9) {1} (by exact @cf43a8d6ad4b465a5)
    (by omega) (by decide) (fun h => by exact @s15pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem ccdb9d416c153fdb3 : Universal (edge ce4b1d279fc56f84a) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce4b1d279fc56f84a))).get ([c64fd8bb7a05ee36c, c220e5060b9002851] : List (PortOrder.Rule (edge ce4b1d279fc56f84a))).get 41 20 (by decide) (by decide) (by decide)

theorem s15r4t1 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 4 1) 39 :=
  SingleCatalog.placed _ c9dc831f8650a4003 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c7e6d138ed30a7748) (by decide)

theorem s16pruned (j e : ℕ) (small : 12+j<20) (enough : s16coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cadcae52664f8a659) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c06c78146e8aaafc0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c395757dc8c30df48) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c176190d17fc169f3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c797684985f2a256e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6cd4bdcdadca715a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5e8abc9ca6b73237) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca6e5cda45d87cc8e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdeb93d3db8c6e7db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdf473adef95a5ec6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c21603b8395d42783) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caf8f203929faefaf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c68d619a824893c63) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c440b4ff571c7730c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c871769c0bf253d0a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccffe139a17f9ece9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c74785a99f38d2c95) (by omega)

theorem s17pruned (j e : ℕ) (small : 12+j<20) (enough : s17coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cadcae52664f8a659) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c06c78146e8aaafc0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c395757dc8c30df48) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c176190d17fc169f3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c797684985f2a256e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6cd4bdcdadca715a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5e8abc9ca6b73237) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca6e5cda45d87cc8e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdeb93d3db8c6e7db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdf473adef95a5ec6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c21603b8395d42783) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caf8f203929faefaf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c68d619a824893c63) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c440b4ff571c7730c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c871769c0bf253d0a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccffe139a17f9ece9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c74785a99f38d2c95) (by omega)

theorem s18tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s18coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c32d6cf5ecb249391)) (p:=6) (edge cfb65226eb0e7151b) {1} 3 ⟨s18labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cfb65226eb0e7151b) {1} (by exact @c62908b21e3a45972)
    (by omega) (by decide) (fun h => by exact @s18pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cf0b72f9edcd3e21d : Universal (edge c780109b73ff0f0d0) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c780109b73ff0f0d0))).get ([ce05d1fda54752e89, c9626e1349a475c61] : List (PortOrder.Rule (edge c780109b73ff0f0d0))).get 41 20 (by decide) (by decide) (by decide)

theorem s18r4t1 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 4 1) 39 :=
  SingleCatalog.placed _ cd02511b377cfa42c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cba17abf717f8d56f) (by decide)

theorem s19tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s19coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cdded49ff8987272c)) (p:=6) (edge c1ee757ea4eb6cbf4) {1} 3 ⟨s19labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c1ee757ea4eb6cbf4) {1} (by exact @cda971b846fb74541)
    (by omega) (by decide) (fun h => by exact @s19pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s20pruned (j e : ℕ) (small : 12+j<20) (enough : s20coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c711bdb2353d34815) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7b18f609782454d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c914b1396d0a61cf1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd785e7a6c7fd4ab7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb348c2a473a8d5f8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1073fb52ab942e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cbacf5c3fe662445f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac5cdc0298bd6acc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ccefd9bfa93644ef1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1faf1c2c1fcc0db7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca455b05ad573062e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd23553e14ae672cb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c52062d63582ad32d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd1bba3ad515204f7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c997b590b6ec89a46) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6d1d6cdf6675a6c8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb32ce7a7d2c016d1) (by omega)

def ce4473437bf438e05 : Rule (edge c1bffbaa4fe1b7989) :=
  labelled_rule c1bffbaa4fe1b7989 c506505ea77394bb5 cb6e1647574a31c83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c30876b28851a3487) (by decide) (by decide)

def cac9548d3c95451ab : Rule (edge c921f3a1d866042af) :=
  labelled_rule c921f3a1d866042af c506505ea77394bb5 c7a209c4e529e5ee6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c64a4dabd41f66eb3) (by decide) (by decide)

def c12372d19f86671ae : Rule (edge c921f3a1d866042af) :=
  labelled_rule c921f3a1d866042af c4038fb9b25c265fd c711bdb2353d34815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c9bd0d696e64a108c) (by decide) (by decide)

def cd097dd01058ad77a : Rule (edge ce775d34d86a7d4e6) :=
  labelled_rule ce775d34d86a7d4e6 c23c160a343dda29e c711bdb2353d34815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c9bd0d696e64a108c) (by decide) (by decide)

theorem ce0d2a2fbba2076d5 : Universal (edge c850c0a75d6a7befe) 24 :=
  combine_pieces c850c0a75d6a7befe c6accc095fa8c4730 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @c42c8d491ea659b3c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb525176548d9bb3f : Rule (edge cbf91adc4e0044406) :=
  labelled_rule cbf91adc4e0044406 c610b7f39ce6e06a1 c711bdb2353d34815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c9bd0d696e64a108c) (by decide) (by decide)

theorem c59d6e95759529e90 : Universal (edge cbafae4f2c228a9ec) 27 :=
  by_window ([c0bc4d30b46d692cd, cb0a7d1fc30c07512, cd218d4981226a698] : List (Rule (edge cbafae4f2c228a9ec))).get 27 0 12 (by decide) (by decide)

def c075a0fe3d11381ff : Rule (edge cfd639a2d022786ed) :=
  labelled_rule cfd639a2d022786ed c8fc51f7eb37c7936 c711bdb2353d34815 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c9bd0d696e64a108c) (by decide) (by decide)

theorem s21pruned (j e : ℕ) (small : 12+j<20) (enough : s21coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c711bdb2353d34815) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7b18f609782454d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c914b1396d0a61cf1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd785e7a6c7fd4ab7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb348c2a473a8d5f8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1073fb52ab942e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cbacf5c3fe662445f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac5cdc0298bd6acc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ccefd9bfa93644ef1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1faf1c2c1fcc0db7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca455b05ad573062e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd23553e14ae672cb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c52062d63582ad32d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd1bba3ad515204f7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c997b590b6ec89a46) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6d1d6cdf6675a6c8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb32ce7a7d2c016d1) (by omega)

theorem s22pruned (j e : ℕ) (small : 12+j<20) (enough : s22coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cdd996fb7208bfbb2) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca4708e71b5894c03 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c8340b3974999214c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4a4b2c061b8f4f8a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb9c96cbeb980ea73) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caac52de2b3476866 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c09c18c22bff63020) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8f2090c8773cd074 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cbd74a9119f2c21a2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49b0d42486fd1e32 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c0ecfe42782329df7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c23e0c8220ce11a15 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cdbcb0c917eb65351) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce17169b613f555c9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0f02f119784260b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c3579d2d0ec6534 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9def67e553e6afdf) (by omega)

theorem c5fa4a68e7c49d491 : Universal (edge c31e85e734cbc8abb) 26 :=
  combine_pieces c31e85e734cbc8abb cb360f84607801e9a ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @c9aa2ee87cb74f0cd) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem s23pruned (j e : ℕ) (small : 12+j<20) (enough : s23coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cdd996fb7208bfbb2) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca4708e71b5894c03 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c8340b3974999214c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4a4b2c061b8f4f8a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb9c96cbeb980ea73) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caac52de2b3476866 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c09c18c22bff63020) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8f2090c8773cd074 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cbd74a9119f2c21a2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49b0d42486fd1e32 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c0ecfe42782329df7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c23e0c8220ce11a15 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cdbcb0c917eb65351) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce17169b613f555c9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0f02f119784260b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c3579d2d0ec6534 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9def67e553e6afdf) (by omega)

theorem s24tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s24coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c7dc30c9306f098aa)) (p:=6) (edge cbd3f94cc220e7a6c) {1} 3 ⟨s24labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cbd3f94cc220e7a6c) {1} (by exact @c43757c9e20e9178e)
    (by omega) (by decide) (fun h => by exact @s24pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s24r5t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 5 0) 39 :=
  SingleCatalog.placed _ c79a9fe3fe2e07844 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c00099eaf09328158) (by decide)

noncomputable def c2a5f16f0620079b5 : PortOrder.Rule (edge c4f57d2f458923b0d) :=
  PortOrder.labelled c4f57d2f458923b0d (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c765f93266db13b53 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c765f93266db13b53 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c56b745da0dbe6b96) (by exact @c7227043c9b76d235))
    ccb9303d91618021b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f57d2f458923b0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c765f93266db13b53 c506505ea77394bb5) p)) (ccb9303d91618021b e.1) (ccb9303d91618021b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c64e0eaf49654df99 : Universal (edge c8ea6ba05c19b227a) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8ea6ba05c19b227a))).get ([c01948c0d89e3ab94, c13040bc755b79fe3] : List (PortOrder.Rule (edge c8ea6ba05c19b227a))).get 39 19 (by decide) (by decide) (by decide)

theorem s25tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s25coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ca925825b7c928a1f)) (p:=6) (edge c4338381d8aff4486) {1} 3 ⟨s25labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c4338381d8aff4486) {1} (by exact @ccff7f6ff52c5d743)
    (by omega) (by decide) (fun h => by exact @s25pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s25r5t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 5 0) 39 :=
  SingleCatalog.placed _ c001cd02ceb9cba96 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c1ac1bdf8f244fbc3) (by decide)

def ca4b1a56814cadcd0 : Rule (edge ce698bd8a80ca3a8e) :=
  labelled_rule ce698bd8a80ca3a8e c506505ea77394bb5 c2c959c43180b9a71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c01bc79ae3dc6841c) (by decide) (by decide)

theorem ceee6868957c884e6 : Universal (edge c00b1a30da68c93f8) 16 :=
  by_window ([cf009a98d8224f9dc, c30155137e99904a2] : List (Rule (edge c00b1a30da68c93f8))).get 16 0 8 (by decide) (by decide)

theorem c024b9da1a99a815b : Universal (edge c3ba6c7ed883c8228) 24 :=
  ScoreSeed.by_scores ([c7985ddf5c105c104, c642c8d681270d7e4, c53d10605fbdc895b] : List (Rule (edge c3ba6c7ed883c8228))).get 24 9 13 (by decide) (PortOrder.turn_middle (D:=edge c3ba6c7ed883c8228) (E:=edge c5459fc1fe91d7594) (by decide) c5c5a6506f3283f73 (by decide))

theorem ce08406c94904d30d : Universal (edge cfba7c165952a9ff2) 18 :=
  combine_pieces cfba7c165952a9ff2 c1f452eea28d06712 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11]).get
    18 2 (by exact @c7b8bb114ff116f15) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ceab8db0cf7ffa16f : Universal (edge c29edf5805f5a8d53) 20 :=
  combine_pieces c29edf5805f5a8d53 c9807b9b66ba22740 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c16240bf351cf2f27) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c51816626c9d0dbf8 : Rule (edge c7791b74b14434f96) :=
  labelled_rule c7791b74b14434f96 c506505ea77394bb5 cff654abcf2d3338e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cbf63e7ab0218fa9b) (by decide) (by decide)

def c37e7946213305963 : Rule (edge c7e0b3e6cc3e2bd3b) :=
  labelled_rule c7e0b3e6cc3e2bd3b c506505ea77394bb5 c62ac75b7d23f6f7b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c56b19a7e0cf635ce) (by decide) (by decide)

def ce0a4f577e1dfcb27 : Rule (edge c8c5882f412d794ae) :=
  labelled_rule c8c5882f412d794ae c23c160a343dda29e cc5f456627f2f5731 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @ce7158f223d6abf2c) (by decide) (by decide)

theorem c91e6044457b2c1ba : Universal (edge c8538e0bf45ee820d) 20 :=
  combine_pieces c8538e0bf45ee820d c5a82fd754ddec8d5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c4c0ece1d2821e4fa) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c764b1a40ac5923d2 : Rule (edge c670de6d0b172736e) :=
  labelled_rule c670de6d0b172736e c6908af8c87dfe9b6 cc48aa8d368a5d3a6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    4 18 (by exact @cad6b16d14ebaaee9) (by exact @c8c636aa5141807ad) (by decide) (by decide)

def c319aac825f4573e9 : Rule (edge c124b9397d1f11647) :=
  labelled_rule c124b9397d1f11647 c506505ea77394bb5 ce17d36affd25403c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf9372eaf452b50f6) (by decide) (by decide)

def c63be06bab23d8d14 : Rule (edge c56e1aabd65aaae8a) :=
  labelled_rule c56e1aabd65aaae8a c506505ea77394bb5 cd29aaa4e28d5ac3b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c904e19d7e24dbe83) (by decide) (by decide)

theorem c4f1aefc805c9a16c : Universal (edge cd6f3b6234e71e056) 18 :=
  LeafCertificates.relabel cd6f3b6234e71e056 c1f452eea28d06712 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c7b8bb114ff116f15) (by decide)

def ce049a3bda3b43301 : Rule (edge c23901697193a724b) :=
  labelled_rule c23901697193a724b c84e880ccf1d94675 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @c609bf9fbcbaa6bce) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7e407efe15db6bf3 : Rule (edge ce2a9b67fe38c8d31) :=
  labelled_rule ce2a9b67fe38c8d31 cff54ade383b2acde c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @c768402fbf0e41faa) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3d1ea07c708a3f3d : Universal (edge cdd256377229e1a78) 18 :=
  LeafCertificates.relabel cdd256377229e1a78 c905f27c27605b867 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c0c9281bdd9e00576) (by decide)

theorem s30r2t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c8fe1cb693f1cb9f1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c8b79e99e96be3693) (by decide)

def c31a07de2704933f9 : Rule (edge c7cf82ecde0975313) :=
  labelled_rule c7cf82ecde0975313 cfc9ecb610f1c119e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @ce9be0128e5895ec9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce4a0dc2e2db3f8d4 : Universal (edge cffb7e3cb6ad4bf2c) 37 :=
  ScoreSeed.by_scores ([c40853185dc4e4324, c92f54ba0b39973ef, c1ae45e67146e5024] : List (Rule (edge cffb7e3cb6ad4bf2c))).get 37 15 20 (by decide) c3a4562e69e2f94fb

theorem c83ef4c07ffcc2df8 : Universal (edge ce79217ca34e5e2b6) 39 :=
  ScoreSeed.by_scores ([c03a94aa0518bb6cf, c4efdf464fc7d1282, c3cf8fe2e14850c65] : List (Rule (edge ce79217ca34e5e2b6))).get 39 17 21 (by decide) ccb2eb42c089ff375

theorem cdb610428a4de3835 : Universal (edge c68ad91129bde52b6) 26 :=
  combine_pieces c68ad91129bde52b6 c1d0a5ce3e737cf8a c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 10 (by exact @c3eaf0584eb41f68f) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c2ed22fe566712117 : Universal (edge c14e8e26fea08bca6) 18 :=
  ScoreSeed.by_scores ([ce095ffa5a7d29ca4, cfe3b9d76c8412a53, c7c33450b9bb42bb7] : List (Rule (edge c14e8e26fea08bca6))).get 18 8 11 (by decide) c3e678de3c4b872bc

theorem cf2359448ecbc3643 : Universal (edge cf7b4b187cddf0585) 36 :=
  ScoreSeed.by_scores ([c7d81221db4b075f1, c34020280d7d1eb26] : List (Rule (edge cf7b4b187cddf0585))).get 36 14 19 (by decide) c682bbe0e9c362d82

theorem c6164692bfd9823b3 : Universal (edge cadb8f3d30c9ae04b) 23 :=
  combine_pieces cadb8f3d30c9ae04b ca2fe92346e638599 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 10 (by exact @cabbecbb403ed06c7) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c1149b38888944d31 : Universal (edge c131a271f6d404c95) 23 :=
  by_window ([c278ae1c99bb36485, c5baa90401bce7837] : List (Rule (edge c131a271f6d404c95))).get 23 0 7 (by decide) (by decide)

theorem cf30e8d9b51cc95da : Universal (edge cbc821605987204f0) 33 :=
  ScoreSeed.by_scores ([cacc42b1768b5259a, c3fd9a8ea0900139f] : List (Rule (edge cbc821605987204f0))).get 33 12 17 (by decide) cc8e6bfce55cea5b3

theorem c25e6e9333b2b4a33 : Universal (edge c983fa9c0dff7eefe) 35 :=
  ScoreSeed.by_scores ([cdfad3daf7e8a6a42, c20c679375115cd0d] : List (Rule (edge c983fa9c0dff7eefe))).get 35 13 18 (by decide) c50e3c3ed0e1ba0a2

theorem ceb9324859bcbeeea : Universal (edge cdae85dd84a258dfa) 23 :=
  combine_pieces cdae85dd84a258dfa ce37c9c1d01647fd3 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 10 (by exact @c0be56d304f926a86) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def ce1e88b56553d9e27 : Rule (edge c324e2670c01ddf5c) :=
  labelled_rule c324e2670c01ddf5c c74434ed0c4f554f1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c78e36e0b751635d2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7498d3b1db0942f1 : Universal (edge ce958035e5d86f5ac) 31 :=
  ScoreSeed.by_scores ([c48012cef4e063863, cdac9743e0eb53df5, c64b5521ac6c679ff] : List (Rule (edge ce958035e5d86f5ac))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge ce958035e5d86f5ac) (E:=edge c9c7f36abb847fc5b) (by decide) c5b8c1dfdec1e9f15 (by decide))

def cf7430a55919a4e3f : Rule (edge c99818d1ff75ac85b) :=
  labelled_rule c99818d1ff75ac85b c0b1b60cc0bc4bfa7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @ca3116968117c7b86) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cae312359b58f5bea : Universal (edge cd685f5dfb4106c8c) 20 :=
  combine_pieces cd685f5dfb4106c8c c5607a92330ea54c1 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @cfed6736de6fd3360) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c5858e78d58b50a6e : Rule (edge ce0e10d5e90924ace) :=
  labelled_rule ce0e10d5e90924ace c4781a4657d72e7b6 cc003172c0ee08c04 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    1 22 (by exact @cd06fbaed28e3fe49) (by exact @cae6ac17594a65c06) (by decide) (by decide)

theorem cfd1e24c23a41ba63 : Universal (edge c149549a256df120b) 24 :=
  by_window ([ccd7e58281adabf87, c7c8fe7bf5dd7d7f4, c1831de628190974e] : List (Rule (edge c149549a256df120b))).get 24 0 12 (by decide) (by decide)

theorem c07b169eb5211608a : Universal (edge c614cfc68f3872366) 22 :=
  ScoreSeed.by_scores ([ccdb782a444bc00cd, cfc5ec6dd6c70cd90, c6a3c21fb9f2620d0] : List (Rule (edge c614cfc68f3872366))).get 22 7 11 (by decide) c0569e753e48c9758

def cdd9239078ba582ca : Rule (edge cbbe9cbc310047960) :=
  labelled_rule cbbe9cbc310047960 c4781a4657d72e7b6 c37bea29d9dd98365 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @cf1480eda592b7d19) (by decide) (by decide)

def c7195215e1d9ac0bc : Rule (edge c90386858da001593) :=
  labelled_rule c90386858da001593 c8bf140c5de9acbda c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @ca56a5f70aceea996) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0aef70e4f041f93c : Universal (edge cd0f78e45e6857cd5) 21 :=
  LeafCertificates.relabel cd0f78e45e6857cd5 ca2fe92346e638599 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @cabbecbb403ed06c7) (by decide)

def c78db843845649e5f : Rule (edge c7c74bd998d86c53a) :=
  labelled_rule c7c74bd998d86c53a c4781a4657d72e7b6 ca7b793ad766d64ce ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c0c26d0df732a37db) (by decide) (by decide)

def cdfdf96c9de8ddd9b : Rule (edge c2d5f937cb7a68968) :=
  labelled_rule c2d5f937cb7a68968 c506505ea77394bb5 c38c448d3b36890d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @ceb4dd352b0e13d1f) (by decide) (by decide)

def c07f35271837c3465 : Rule (edge c36c0380b3d4fd9d5) :=
  labelled_rule c36c0380b3d4fd9d5 c4781a4657d72e7b6 c7a6e4408eddf37d6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @cd7282b447b6a6db3) (by decide) (by decide)

def ce50de07f01f503cc : Rule (edge ce638a1573bdc3dd0) :=
  labelled_rule ce638a1573bdc3dd0 c506505ea77394bb5 caf062d8c601c8e5a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cfcf1a83fa1ee1794) (by decide) (by decide)

def c38e789dd29c4b53e : Rule (edge cd5242a80cee68137) :=
  labelled_rule cd5242a80cee68137 c506505ea77394bb5 c97b3119974ce3766 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c5c41e76c87ed36af) (by decide) (by decide)

def c76c8d55510fd7f37 : Rule (edge c51f0c95b5546d059) :=
  labelled_rule c51f0c95b5546d059 c506505ea77394bb5 c49a5dcb4aedf5eed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @ca583b26ed1841850) (by decide) (by decide)

theorem cf389838c08758c0e : Universal (edge c98762f9f600572f9) 23 :=
  combine_pieces c98762f9f600572f9 c2bcec9a3c36cd604 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 3 (by exact @cf5447829fea0dddc) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cc006cf1318dfecaf : Universal (edge c1a519ca8edad9e3a) 37 :=
  ScoreSeed.by_scores ([c2a52d2a7966e4204, c9143e1dde172285a, c315253f2d7aed295, c0a87a38a076a80c3] : List (Rule (edge c1a519ca8edad9e3a))).get 37 16 19 (by decide) cbf4c8e146f81e23f

def c4486a7d39aae6df6 : Rule (edge cd8c9484ad25a9a8e) :=
  labelled_rule cd8c9484ad25a9a8e c506505ea77394bb5 c695c2b79b6552458 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ce4aefae5a9baa3df) (by decide) (by decide)

theorem c97f45650044e34e5 : Universal (edge c8624f7ec8a8fa2c0) 19 :=
  combine_pieces c8624f7ec8a8fa2c0 c905f27c27605b867 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    18 8 (by exact @c0c9281bdd9e00576) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem cdb2b07c713d0af02 : Universal (edge c52093491b3c14d09) 22 :=
  combine_pieces c52093491b3c14d09 ce812bd8408ce6813 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 3 (by exact @cc27cc735048013e2) (by exact @c23283b870e88006f) (by decide) (by decide)

def c5804e10d1273b9b9 : Rule (edge c26115490bd6a5743) :=
  labelled_rule c26115490bd6a5743 c506505ea77394bb5 cda3c8e7c3df8c05d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c9d6b425fcb3d30cc) (by decide) (by decide)

theorem c6356e40b9774e7b6 : Universal (edge c7f25a70412818429) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7f25a70412818429))).get ([cd58ad5572592ed6d] : List (PortOrder.Rule (edge c7f25a70412818429))).get 24 12 (by decide) (by decide) (by decide)

theorem ca3045a3d6c2f0256 : Universal (edge c7e3c5afb8684fa61) 35 :=
  ScoreSeed.by_scores ([c80a230c6dc45ecc0, ce2277bba080a7b80] : List (Rule (edge c7e3c5afb8684fa61))).get 35 15 19 (by decide) c734a509b3cf11d9f

def ca06384dbf1d84a4c : Rule (edge ce3ecf71c2aac6959) :=
  labelled_rule ce3ecf71c2aac6959 cdd97d587af39d816 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c284d8265081299e3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c28a1278863257f13 : Universal (edge c41d359ba132bcc9e) 39 :=
  ScoreSeed.by_scores ([c8191d7a2dea4e464, c65bda7a5584041d1, ca70aebae53215791] : List (Rule (edge c41d359ba132bcc9e))).get 39 18 21 (by decide) c5e70c62c5fdc4899

theorem c0f409386401fb84b : Universal (edge cf8dedcbf1f856e09) 31 :=
  ScoreSeed.by_scores ([ce3a516bef9f3296b, cf18cec4d92537225] : List (Rule (edge cf8dedcbf1f856e09))).get 31 13 17 (by decide) c6b877313b5bc59bc

theorem c3c575d7a5ea76376 : Universal (edge ce134da8f0739bac8) 35 :=
  ScoreSeed.by_scores ([c55d9419c70dbd97e, c330d1f3eeef3c888] : List (Rule (edge ce134da8f0739bac8))).get 35 15 19 (by decide) c22722db07a7a7569

def c6177d226014e9a60 : Rule (edge c99e69d01289e5170) :=
  labelled_rule c99e69d01289e5170 cbfc68e464fccf534 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c04d197abdb35671b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s36r2t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c2156f26585c789a3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cea5713a9e6426b07) (by decide)

def c5519ec47d8ce4518 : Rule (edge cd99272c19d8984c1) :=
  labelled_rule cd99272c19d8984c1 c59edf5a6abb6510a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c6f641546fb682041) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2d21b1b60b436be9 : Universal (edge c21e46da64288e29e) 37 :=
  ScoreSeed.by_scores ([c88888f772ba6549f, c971d23309fbb5858] : List (Rule (edge c21e46da64288e29e))).get 37 15 20 (by decide) c93798b5b25b13e5f

theorem cd2bca251f4e6ac25 : Universal (edge c757737daa955aa8a) 39 :=
  ScoreSeed.by_scores ([cbb69f42d733a80cc, ccccf08eb2df0ddf3, c2cab98574df656bf] : List (Rule (edge c757737daa955aa8a))).get 39 17 21 (by decide) c79bf4a61a1ca2067

theorem ce11f1602b1830e32 : Universal (edge c93efc5e7841fa78d) 26 :=
  combine_pieces c93efc5e7841fa78d c1d0a5ce3e737cf8a c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 8 (by exact @c3eaf0584eb41f68f) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem s36r1t1 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 1 1) 33 :=
  SingleCatalog.placed _ ca7baefac8e32bf24 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cb221f28869ca63e9) (by decide)

theorem c8bcb6821626000a3 : Universal (edge c7157c27535ed5e62) 35 :=
  ScoreSeed.by_scores ([cd1daa88426529f72, c77889cb81b32a8ac] : List (Rule (edge c7157c27535ed5e62))).get 35 15 19 (by decide) ca261eea248bb5b74

theorem c74eb24646237d6b1 : Universal (edge cc2b49a1b817791f8) 21 :=
  combine_pieces cc2b49a1b817791f8 ca2fe92346e638599 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 8 (by exact @cabbecbb403ed06c7) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c098b600bc71dfbf2 : Rule (edge c0b753d1b0ee86daf) :=
  labelled_rule c0b753d1b0ee86daf c1116cac881849225 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @c3fd9e8d265fd0267) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c0b15df24fbbce135 : Universal (edge c1b125dcf41ad76cb) 33 :=
  PortOrder.by_crossing ([cabc0fee24a5a1b48] : List (Rule (edge c1b125dcf41ad76cb))).get ([cb784a4c67cad59a2, c53a5b2a6bac75568] : List (PortOrder.Rule (edge c1b125dcf41ad76cb))).get 33 16 (by decide) (by decide) (by decide)

theorem c0e22d3bde516d2e3 : Universal (edge c9be8f33fd60cdbfb) 35 :=
  PortOrder.by_crossing ([c11709ee546898e54] : List (Rule (edge c9be8f33fd60cdbfb))).get ([c696b23b310a11031, c9ab271d3a1ba7d82] : List (PortOrder.Rule (edge c9be8f33fd60cdbfb))).get 35 17 (by decide) (by decide) (by decide)

def c0e767234fb4e7c91 : Rule (edge c79b99c447148cd72) :=
  labelled_rule c79b99c447148cd72 c2684730051782354 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c18a121e693d71bd2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c01ab4201190a112a : Universal (edge c0a48e5326d6a6a5b) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0a48e5326d6a6a5b))).get ([cb7bc987c0cedc589] : List (PortOrder.Rule (edge c0a48e5326d6a6a5b))).get 34 17 (by decide) (by decide) (by decide)

theorem ca19c0cbe8b7f87aa : Universal (edge ca4c8f11c9f8e02e1) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca4c8f11c9f8e02e1))).get ([c96e1163f11b68d9d] : List (PortOrder.Rule (edge ca4c8f11c9f8e02e1))).get 38 19 (by decide) (by decide) (by decide)

theorem c5a25a22431b93000 : Universal (edge c83628180a25f31f7) 40 :=
  ScoreSeed.by_scores ([c2c2d3d94500c3c13, cf0b6e26dfe09e18f] : List (Rule (edge c83628180a25f31f7))).get 40 18 21 (by decide) c67662f1471f3fe76

theorem s37r0t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 0 0) 29 :=
  SingleCatalog.placed _ c01fd8ededcf384ec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0a92622b99c8aa38) (by decide)

theorem s37r1t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 1 0) 31 :=
  SingleCatalog.placed _ c8caa6e8fe3dc9524 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c912bc866c165d60d) (by decide)

theorem s37r2t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 2 0) 33 :=
  SingleCatalog.placed _ cb015b1cfe4849575 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cf1ca492fecb634dc) (by decide)

theorem c0ba78d79f04fddbe : Universal (edge cb2615258f37055a9) 37 :=
  ScoreSeed.by_scores ([c74485c2ca95481b8, cd9ee9760ff3307ca, c97487d48301068a1] : List (Rule (edge cb2615258f37055a9))).get 37 16 21 (by decide) (PortOrder.turn_middle (D:=edge cb2615258f37055a9) (E:=edge c8c1d6f3c66d087af) (by decide) c7682880950d16b4f (by decide))

def c2d62886f4afa42c2 : Rule (edge c1dc70099777bb58c) :=
  labelled_rule c1dc70099777bb58c cb4d4c2aff1bc080c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c524ef42d0378768d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd5499aeca367c922 : Universal (edge c853f10b8127efa22) 20 :=
  by_window ([cdb3b72013d4aa30e, c1ce45b960e122efb] : List (Rule (edge c853f10b8127efa22))).get 20 9 0 (by decide) (by decide)

theorem s37r0t1 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c2de7984790cc8f3e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cbf5341d52d2696ff) (by decide)

theorem ccb6730bf2e5b5fe2 : Universal (edge c0ff7336f9a97e868) 20 :=
  combine_pieces c0ff7336f9a97e868 c71cb3d2b7b30b9ce c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @c74300b0fe4835f04) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c7825d8f3c6482409 : Universal (edge c2d1a31d7ade59762) 37 :=
  ScoreSeed.by_scores ([cf3592809ec247e38, c870908d9fee01d53, ce21565df40ca42b7] : List (Rule (edge c2d1a31d7ade59762))).get 37 16 21 (by decide) cb7befafbe6861089

theorem cf55b2ee84c182a3a : Universal (edge c6981f90998c68784) 22 :=
  combine_pieces c6981f90998c68784 cf9afa69724ed1c1d ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @cb1c0e6cb683f6ef8) (by exact @c68464053bd157197) (by decide) (by decide)

theorem s37r0t2 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 0 2) 33 :=
  SingleCatalog.placed _ cfa556f3abea5571a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cae0562e582a7b52a) (by decide)

theorem cb340f815fad2cb01 : Universal (edge c9969e3f533dd1769) 37 :=
  ScoreSeed.by_scores ([c4767cb1dd5e576db, c0d8eda7fd3ca960a, cbe040ebbe61a90a1] : List (Rule (edge c9969e3f533dd1769))).get 37 16 21 (by decide) c06079da4812425fb

theorem c26daa4ac112a28ed : Universal (edge c0919155b51113142) 21 :=
  combine_pieces c0919155b51113142 c7df8c8389abae15e c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c1e9d5b2be5bd1b20) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cd754f9aa1c67493f : Universal (edge c0197c66d991064ba) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0197c66d991064ba))).get ([cf1457fa6cc8af70d, c77abd2fd95d6a0fe] : List (PortOrder.Rule (edge c0197c66d991064ba))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def cf8475e854fbc82de : PortOrder.Rule (edge c6d1e29b939d94402) :=
  PortOrder.labelled c6d1e29b939d94402 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 17 18 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce3791dfb46f8b5df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 ce3791dfb46f8b5df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c4699715a5e9e6b57) (by exact @c7227043c9b76d235))
    c42b2d2c1a0679ff3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d1e29b939d94402.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce3791dfb46f8b5df c506505ea77394bb5) p)) (c42b2d2c1a0679ff3 e.1) (c42b2d2c1a0679ff3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2672bdfbc36ed66b : PortOrder.Rule (edge c56b00dbe27485236) :=
  PortOrder.labelled c56b00dbe27485236 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce3791dfb46f8b5df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 ce3791dfb46f8b5df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c4699715a5e9e6b57) (by exact @c7227043c9b76d235))
    c73856dbef4d78dd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56b00dbe27485236.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce3791dfb46f8b5df c506505ea77394bb5) p)) (c73856dbef4d78dd0 e.1) (c73856dbef4d78dd0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c2fd453e179c489c7 : Universal (edge c4ad45b036838b27d) 29 :=
  ScoreSeed.by_scores ([c3cc871073b216373, cd5670763dd5b9afb] : List (Rule (edge c4ad45b036838b27d))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge c4ad45b036838b27d) (E:=edge cdcb28abe41c350d9) (by decide) cfb45b1f98887956c (by decide))

theorem c47d05b53e0ba93eb : Universal (edge cd8d7cd49e045951f) 31 :=
  ScoreSeed.by_scores ([cf29616eb9dceb52d, cf556889d721a847f] : List (Rule (edge cd8d7cd49e045951f))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge cd8d7cd49e045951f) (E:=edge cadf4d1451ebbfba3) (by decide) cfd62fcf76c43818b (by decide))

def cdd30a812c2d5ff7c : Rule (edge c95e5ab03a5625f61) :=
  labelled_rule c95e5ab03a5625f61 c23c160a343dda29e c73fd7d8dbb23476a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c95adfc7aa04ab1c7) (by decide) (by decide)

def cdf8bb4706547caad : Rule (edge c53f7fccb5829264e) :=
  labelled_rule c53f7fccb5829264e c610b7f39ce6e06a1 c73fd7d8dbb23476a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c95adfc7aa04ab1c7) (by decide) (by decide)

def c588c8bfb4a9b6ffd : Rule (edge c7f734e7641fa5812) :=
  labelled_rule c7f734e7641fa5812 c8fc51f7eb37c7936 c73fd7d8dbb23476a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c95adfc7aa04ab1c7) (by decide) (by decide)

theorem c9e6f423120286c9a : Universal (edge c9b4eeaea80f09453) 31 :=
  ScoreSeed.by_scores ([c97229218793e1ee2, cfd6574766adb50c6] : List (Rule (edge c9b4eeaea80f09453))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c9b4eeaea80f09453) (E:=edge c44741940bc6effe1) (by decide) cf279aa44d5242fb0 (by decide))

theorem c38c3ff4df051169a : Universal (edge cd2ea45b97d15e8c0) 20 :=
  combine_pieces cd2ea45b97d15e8c0 c73fd7d8dbb23476a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c95adfc7aa04ab1c7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4bd48a92abd8ffb1 : Universal (edge c77bace34d6986440) 20 :=
  combine_pieces c77bace34d6986440 c73fd7d8dbb23476a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c95adfc7aa04ab1c7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cd85f707dc60cdb8b : Universal (edge caf293434fb90a9a6) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge caf293434fb90a9a6))).get ([ce09a1bdbc78553c7] : List (PortOrder.Rule (edge caf293434fb90a9a6))).get 34 17 (by decide) (by decide) (by decide)

theorem caf40b887a775989b : Universal (edge cdeb061173c41f7b5) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdeb061173c41f7b5))).get ([c252556cb9ecafcd7] : List (PortOrder.Rule (edge cdeb061173c41f7b5))).get 38 19 (by decide) (by decide) (by decide)

theorem c0d71414e9193ebc9 : Universal (edge c80dd656dd0de2710) 40 :=
  ScoreSeed.by_scores ([c8d20681662ba3851, c1b9fc88b3d4c31d0] : List (Rule (edge c80dd656dd0de2710))).get 40 18 21 (by decide) c60ef2b5770ea7ac3

theorem s39r0t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 0 0) 29 :=
  SingleCatalog.placed _ cf9bb9c57d77f7e2c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c742e243ba93eee44) (by decide)

theorem s39r1t0 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 1 0) 31 :=
  SingleCatalog.placed _ c207cf4f78e1f61b4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c6874f9d02a64ddf6) (by decide)

theorem c359562f8858f5640 : Universal (edge c38eabd4c8a843d1a) 33 :=
  ScoreSeed.by_scores ([c3e3f69f07672d26e, ce4356d6ba361ae48] : List (Rule (edge c38eabd4c8a843d1a))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c38eabd4c8a843d1a) (E:=edge c594b6a271358187e) (by decide) c6d502b156d4cd4ca (by decide))

theorem cd592ab849adf28b6 : Universal (edge c17697cd87351b6cf) 35 :=
  ScoreSeed.by_scores ([c08cdc746b7202305, c10b5199a36a7744e] : List (Rule (edge c17697cd87351b6cf))).get 35 15 20 (by decide) (PortOrder.turn_middle (D:=edge c17697cd87351b6cf) (E:=edge c55daf4f0cf525da7) (by decide) c8f74b7bf6e1adcab (by decide))

theorem c3786cc7afffca514 : Universal (edge cbe62eb7125aa2ca5) 37 :=
  ScoreSeed.by_scores ([cd39c65c3b65207d4, c5841078a3990aed9, ce16be1f8ec91da82] : List (Rule (edge cbe62eb7125aa2ca5))).get 37 16 21 (by decide) (PortOrder.turn_middle (D:=edge cbe62eb7125aa2ca5) (E:=edge cd2d70e38e0ec4465) (by decide) ccfb3babff88713a9 (by decide))

def c8560ef8dfff5f9a3 : Rule (edge cb7677a9283a4c20d) :=
  labelled_rule cb7677a9283a4c20d c1e728e92381830d0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @cc5208171af4dc2ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s39r0t1 : Universal (PendantPivot.Growth (edge cf9bb9c57d77f7e2c) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c3adc3a51f5ef20b7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c1d59a8b3f36c5e3d) (by decide)

theorem ccdf661d68f9f737c : Universal (edge cf198b25b02367e28) 33 :=
  ScoreSeed.by_scores ([c3eed62a389b6ba06, c92054d54787fbf94] : List (Rule (edge cf198b25b02367e28))).get 33 14 19 (by decide) c28740c37b98b2b29

theorem c623fa6f496f9a393 : Universal (edge c1adcc1814e0bb7e9) 35 :=
  ScoreSeed.by_scores ([c0bbac3fcb752beac, c130f44831a2bb359] : List (Rule (edge c1adcc1814e0bb7e9))).get 35 15 19 (by decide) c9ca1fdefa603e91f

theorem cc8aa2139f457a8f2 : Universal (edge ca10e7b0edbb31585) 37 :=
  ScoreSeed.by_scores ([c9b71c5792f89512b, cbc99df0232cccb71, cc48ca4616ec5a716] : List (Rule (edge ca10e7b0edbb31585))).get 37 16 21 (by decide) c951c011529d53c65

theorem ca57af5b3476bf2ea : Universal (edge c0313f4ad0839dc04) 22 :=
  combine_pieces c0313f4ad0839dc04 cf9afa69724ed1c1d ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @cb1c0e6cb683f6ef8) (by exact @caebbbf057151104b) (by decide) (by decide)

def c47222e5c914523db : Rule (edge c7b754f1e0708c543) :=
  labelled_rule c7b754f1e0708c543 c506505ea77394bb5 c683bb920bda36d31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce2f9fd900c4892fc) (by decide) (by decide)

theorem cbc07a3031f3c5753 : Universal (edge c1104ecd3335fbbb6) 20 :=
  combine_pieces c1104ecd3335fbbb6 c88231e3916e0bffc c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c33c80387d789a1df) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c491ba9958ac30cfd : Universal (edge caedfcd7d4a61e114) 37 :=
  ScoreSeed.by_scores ([c2251123e982a8610, c09e6076fae5142cf, c3a1ef69688117a3b] : List (Rule (edge caedfcd7d4a61e114))).get 37 16 21 (by decide) c2e374aef55823dcb

def c5c2e47e742775060 : Rule (edge c7c50a2baee33cb89) :=
  labelled_rule c7c50a2baee33cb89 c506505ea77394bb5 c6443fc4e1d9b6e09 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf0c75cd4e99d0f84) (by decide) (by decide)

theorem c7d4632bf9b964768 : Universal (edge cef709fd2d8ef232f) 14 :=
  combine_pieces cef709fd2d8ef232f cb23c182c358a1c85 c1fbf6d32ad0cb882 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @cf33c9a4adf39e0a3) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c80ac30b7f2489da4 : Universal (edge c5e475ffd95c6689f) 16 :=
  combine_pieces c5e475ffd95c6689f cb23c182c358a1c85 c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 2, .inr 3]).get
    14 6 (by exact @cf33c9a4adf39e0a3) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c0c28873abbed1615 : Universal (edge c89bafd252be41ef3) 18 :=
  combine_pieces c89bafd252be41ef3 cb23c182c358a1c85 ce9a9fe1773e586bb ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 2, .inr 3, .inr 4]).get
    14 8 (by exact @cf33c9a4adf39e0a3) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem c38041a2b0add02ad : Universal (edge c06f181a50e60e370) 20 :=
  combine_pieces c06f181a50e60e370 cbb74eeeff018e29d c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @cf199add7cdac1972) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem ceb32a95ded641b6a : Universal (edge c70e94b57c3c590b1) 17 :=
  combine_pieces c70e94b57c3c590b1 cb23c182c358a1c85 c5653410f4c615d03 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 7 (by exact @cf33c9a4adf39e0a3) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem cc3a88cf09b8c61d9 : Universal (edge c2c69c37ca23be05f) 19 :=
  combine_pieces c2c69c37ca23be05f cb23c182c358a1c85 c27f045482b4c24b2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    14 9 (by exact @cf33c9a4adf39e0a3) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem c08443347be7f1fa6 : Universal (edge cafedc84ab54e1c18) 21 :=
  combine_pieces cafedc84ab54e1c18 cb23c182c358a1c85 c34c48e5c53b21761 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    14 11 (by exact @cf33c9a4adf39e0a3) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

def c22e0706a7dadbfb0 : Rule (edge c14d47e3d34357db8) :=
  labelled_rule c14d47e3d34357db8 c23c160a343dda29e cbb74eeeff018e29d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cf199add7cdac1972) (by decide) (by decide)

theorem c4c9984e5a7ea3bdd : Universal (edge c24335fde352c2900) 22 :=
  combine_pieces c24335fde352c2900 c96c41e37559dd2b6 cb23c182c358a1c85 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 14 (by exact @cbc9e560ed3051062) (by exact @cf33c9a4adf39e0a3) (by decide) (by decide)

def c9c8c40e730445719 : Rule (edge ce58ac5c82aabc6fc) :=
  labelled_rule ce58ac5c82aabc6fc c610b7f39ce6e06a1 cbb74eeeff018e29d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @cf199add7cdac1972) (by decide) (by decide)

theorem c5183eefeb54fb5b6 : Universal (edge cf11ed0f8f30f4182) 23 :=
  combine_pieces cf11ed0f8f30f4182 cc75d4a35d0cdd7f6 cb23c182c358a1c85 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 14 (by exact @c2a80cc858f0d06cc) (by exact @cf33c9a4adf39e0a3) (by decide) (by decide)

def c273147356ace3064 : Rule (edge c40918dbb466a0a0d) :=
  labelled_rule c40918dbb466a0a0d c8fc51f7eb37c7936 cbb74eeeff018e29d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @cf199add7cdac1972) (by decide) (by decide)

theorem c23bf0a9958155b62 : Universal (edge ce82e7037d58b24ed) 19 :=
  combine_pieces ce82e7037d58b24ed cb23c182c358a1c85 c65e7cadb0bbe655b ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    14 9 (by exact @cf33c9a4adf39e0a3) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem ca7bee42ff697644b : Universal (edge cd30023222afc9ded) 21 :=
  combine_pieces cd30023222afc9ded cb23c182c358a1c85 c16c79a23bb67a484 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    14 11 (by exact @cf33c9a4adf39e0a3) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem c6bafa11a0276bc19 : Universal (edge c84c2a039c5128d73) 20 :=
  combine_pieces c84c2a039c5128d73 cbb74eeeff018e29d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @cf199add7cdac1972) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf58caa91fac1c795 : Universal (edge cf1df297981e5e8ef) 22 :=
  combine_pieces cf1df297981e5e8ef c1e9a23e9944f1979 cb23c182c358a1c85 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 14 (by exact @cc1895bc35dc55235) (by exact @cf33c9a4adf39e0a3) (by decide) (by decide)

theorem c900f27dcff6947e3 : Universal (edge cafe0533d0ee97d5d) 21 :=
  combine_pieces cafe0533d0ee97d5d cb23c182c358a1c85 c93b14bb413803bef ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    14 11 (by exact @cf33c9a4adf39e0a3) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem c5f572e14daa4b25b : Universal (edge c01cb2b4890a03214) 20 :=
  combine_pieces c01cb2b4890a03214 cbb74eeeff018e29d c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @cf199add7cdac1972) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c2864cabf57f4d6b7 : Universal (edge cf619a375d7993063) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf619a375d7993063))).get ([c5c797fbb0c731389] : List (PortOrder.Rule (edge cf619a375d7993063))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def c1fc36e3ab93ae2d5 : PortOrder.Rule (edge ce1ed05ce6ebcc12f) :=
  PortOrder.labelled ce1ed05ce6ebcc12f (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cdf7903c96a3377e2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cdf7903c96a3377e2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c26e65a680ef79dbc) (by exact @c7227043c9b76d235))
    c73856dbef4d78dd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1ed05ce6ebcc12f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cdf7903c96a3377e2 c506505ea77394bb5) p)) (c73856dbef4d78dd0 e.1) (c73856dbef4d78dd0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s41r0t0 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 0 0) 29 :=
  SingleCatalog.placed _ cc7a04426b8712f82 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c07425f81cb1eca5d) (by decide)

theorem c99afbf60e0b4ed49 : Universal (edge cec989a2ba74f3943) 31 :=
  ScoreSeed.by_scores ([cd0a843bf9cbd3260, c1741e68f28d1d6b4] : List (Rule (edge cec989a2ba74f3943))).get 31 14 15 (by decide) c84f7dcf42215f9d5

theorem s41r2t0 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 2 0) 33 :=
  SingleCatalog.placed _ c232a8b8f6a356113 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cf848422d9f272e61) (by decide)

theorem s41r3t0 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 3 0) 35 :=
  SingleCatalog.placed _ ce7f72c91f4b7823a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c9d80cdda1f66521b) (by decide)

theorem ca588a6c9f9881147 : Universal (edge c74c62e82eba5cd8f) 37 :=
  ScoreSeed.by_scores ([c6569887066ff1616, c58e7124d597e9a35, cec6af19f8cf7517e] : List (Rule (edge c74c62e82eba5cd8f))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge c74c62e82eba5cd8f) (E:=edge ccc17776f0d47babe) (by decide) cc42ded8e9bbba034 (by decide))

theorem cd5ac0a8b6f1c733d : Universal (edge c042b56194fa76b97) 31 :=
  ScoreSeed.by_scores ([c33af1767379fca4c, ccf72ecccb4045e30] : List (Rule (edge c042b56194fa76b97))).get 31 14 15 (by decide) c359445f3f30c87a1

theorem c454010b7ae395af9 : Universal (edge cb49cd43966169922) 33 :=
  ScoreSeed.by_scores ([c2a8cd4bd7bf7286c, c770c0c6ef3ddad9b, c80ecb604fef9ea35] : List (Rule (edge cb49cd43966169922))).get 33 15 19 (by decide) ca50bc5189fc6f337

theorem c3040596525e155c1 : Universal (edge c47f1965202715c84) 35 :=
  ScoreSeed.by_scores ([c7a887ef50362a138, c4662b83ab4fb7d32, c0ee1c1dee5625e41] : List (Rule (edge c47f1965202715c84))).get 35 16 19 (by decide) cb41dab1cbebea52b

theorem c711f3b5b489dc117 : Universal (edge c298dd55036145811) 33 :=
  ScoreSeed.by_scores ([cc42704dc97776b91, c02f40ceff2460ba1, c360c8cc46929f120] : List (Rule (edge c298dd55036145811))).get 33 15 19 (by decide) c2926e2bb035d21c4

theorem c4f3f58fe9eb8cbe7 : Universal (edge c8dd11ba22e8fda82) 28 :=
  ScoreSeed.by_scores ([cd5904e9b2bfd1fdb, cb375d83dd91e1658] : List (Rule (edge c8dd11ba22e8fda82))).get 28 13 15 (by decide) c9f34cbf51ec07de2

theorem c9ed78eb4917c24cd : Universal (edge c529d5f621b76d76c) 30 :=
  ScoreSeed.by_scores ([c6ece628aa438d26a, cae823db0773209f1, c8b940bbae69463c8] : List (Rule (edge c529d5f621b76d76c))).get 30 14 15 (by decide) c9e06f155e8cdf25e

theorem c0b893da607e59d3b : Universal (edge cf684ff7998428323) 32 :=
  by_window ([ca8218f3d6a68f5dc, c9fac96de63ca1134] : List (Rule (edge cf684ff7998428323))).get 32 0 16 (by decide) (by decide)

theorem c89018accc06fb7a2 : Universal (edge ccdc90ee4077a9a8a) 34 :=
  by_window ([c1080bc28539078c8, c101b209178ac6eb8] : List (Rule (edge ccdc90ee4077a9a8a))).get 34 0 16 (by decide) (by decide)

theorem c1604035a8c22b3c8 : Universal (edge ca7db14d14aac62fe) 36 :=
  by_window ([cec6916d9627a34bd, cd58f77d7f935c0e3] : List (Rule (edge ca7db14d14aac62fe))).get 36 0 16 (by decide) (by decide)

theorem cb1a59903f41416d9 : Universal (edge c429c4a600b8b6b74) 38 :=
  by_window ([c0e62683b0b2e33b5, ce6c1786af28f9cf6] : List (Rule (edge c429c4a600b8b6b74))).get 38 0 16 (by decide) (by decide)

theorem cda52b634fd492498 : Universal (edge c0138dd6f6e593a7e) 10 :=
  by_window ([cbf801f429166e9cd, c9838fc3a237f0f43, c06c9d81b8a7e1db3, c397862104c8c60d6] : List (Rule (edge c0138dd6f6e593a7e))).get 10 0 5 (by decide) (by decide)

def c5a34494cdd6029ba : Rule (edge c3ced39baa63b33c1) :=
  labelled_rule c3ced39baa63b33c1 c506505ea77394bb5 c206d65c9a2d70351 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c9987786da618ab37) (by decide) (by decide)

theorem s42r2t0 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cc0ca286785bd6243 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cd8d6f5f22e6d1852) (by decide)

theorem s42r3t0 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c21f1cd413ef535d7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2ed80ecab9e3a15e) (by decide)

theorem c0595ccc0ea101f42 : Universal (edge cb462044715601cb5) 37 :=
  by_window ([ced887f21d8b94fac, c8f1fde0e75394d7c] : List (Rule (edge cb462044715601cb5))).get 37 14 0 (by decide) (by decide)

def ca18fab75ce579bee : Rule (edge c220e8ad0bc780338) :=
  labelled_rule c220e8ad0bc780338 c506505ea77394bb5 ce292d54dc114991a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cb34e9bdfac49447f) (by decide) (by decide)

theorem s42r1t1 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c5257700d7a24c0cf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca8f29ee9d2b2760e) (by decide)

theorem s42r2t1 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c51bb47bc1adbca12 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c4ad50106d69a5bc5) (by decide)

theorem s42r0t2 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c13fab07eddbb4b04 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cec87bd56b5ee3f7a) (by decide)

theorem cb9a01bae61eaeb5e : Universal (edge c7679d6d837ea0dcb) 20 :=
  ScoreSeed.by_scores ([cc32b7af81c46a7c0, cd978315e06c5e745] : List (Rule (edge c7679d6d837ea0dcb))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge c7679d6d837ea0dcb) (E:=edge cd8b15d67df29f080) (by decide) c81b39d718a2f6db1 (by decide))

def c2caad7846d11d9aa : Rule (edge ceb002137545c53f6) :=
  labelled_rule ceb002137545c53f6 c506505ea77394bb5 c7a2268ec41c323fc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c85de915f838269d4) (by decide) (by decide)

theorem c4b61ff81122827ee : Universal (edge c88d1e627b0761e2c) 28 :=
  ScoreSeed.by_scores ([cd84e75a081d08083, c0c30d09ea41c18ee] : List (Rule (edge c88d1e627b0761e2c))).get 28 13 15 (by decide) cdb035c0959c4f80f

theorem c7156936a7ebe97bf : Universal (edge c3dd3162e36d50b82) 30 :=
  ScoreSeed.by_scores ([c758a396a28f5fe0d, c38439f42efff9ba4] : List (Rule (edge c3dd3162e36d50b82))).get 30 14 16 (by decide) c621be6f8c9734f12

theorem cdc39c44b9aa9528d : Universal (edge cc3ee1309bf13cbd7) 32 :=
  ScoreSeed.by_scores ([cfc7e934a0eef5776, cbeedaee413fcb23e] : List (Rule (edge cc3ee1309bf13cbd7))).get 32 15 18 (by decide) c35a8d6bc0a50f780

def c4851c15b3fc63a2f : Rule (edge c8bc28a59c10f05e8) :=
  labelled_rule c8bc28a59c10f05e8 c506505ea77394bb5 cecbe151425d84f92 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c0a5598b37a49ba4b) (by decide) (by decide)

theorem c5761156ac8fd957c : Universal (edge c46875971478dfab4) 17 :=
  by_window ([c19965ff63560fc11, ced7a38a78243ccff, c4e77a49d7739e690] : List (Rule (edge c46875971478dfab4))).get 17 1 7 (by decide) (by decide)

theorem cb4954863a2f487a3 : Universal (edge c11b0c63e04ce2453) 21 :=
  combine_pieces c11b0c63e04ce2453 cb2c7f8e61b663342 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @c58890f4cf53591f2) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem ca16789824b0ada41 : Universal (edge c67c7c4c61cbd6976) 18 :=
  by_window ([c349dd7ce3eaf153f, ce4e7a3c5815023db, ce4643e332c15cc5b] : List (Rule (edge c67c7c4c61cbd6976))).get 18 7 0 (by decide) (by decide)

def ca860fc2f30c8cb54 : Rule (edge c6b9400dfe3b914ea) :=
  labelled_rule c6b9400dfe3b914ea c506505ea77394bb5 c5c8f95997cc36621 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c295e185cd7852180) (by decide) (by decide)

def c687d18bd3cc6917c : Rule (edge cde154ec02cc184e9) :=
  labelled_rule cde154ec02cc184e9 c506505ea77394bb5 cc9815b31d8ea0411 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c04f82f9e776165fa) (by decide) (by decide)

def c0aa23ca96655e978 : Rule (edge c149d5fdc1702e371) :=
  labelled_rule c149d5fdc1702e371 c506505ea77394bb5 caaefdb9ed5563c3a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c348548882cf4375c) (by decide) (by decide)

theorem ca0c8c35e88c5f6b4 : Universal (edge c48dce467bc428bae) 15 :=
  by_window ([c4063fc49f0249744, c383a7566ed296bdc] : List (Rule (edge c48dce467bc428bae))).get 15 0 6 (by decide) (by decide)

theorem c085e47eb5277fe6d : Universal (edge cf2756059c80710c7) 40 :=
  by_window ([c6450cfac8c3d7341, cd2e553bc9187943f] : List (Rule (edge cf2756059c80710c7))).get 40 0 20 (by decide) (by decide)

theorem cd314d4098a03a606 : Universal (edge c0829eaa691e841b8) 42 :=
  by_window ([c6ac4f8430ec42843, cebf32b867562965d] : List (Rule (edge c0829eaa691e841b8))).get 42 0 20 (by decide) (by decide)

theorem c858b27cbf054475e : Universal (edge cbffe651c65305c80) 29 :=
  ScoreSeed.by_scores ([c7d710849c2723790, c8859fd97f7158647] : List (Rule (edge cbffe651c65305c80))).get 29 12 15 (by decide) (PortOrder.turn_middle (D:=edge cbffe651c65305c80) (E:=edge c87d6ca3a34009799) (by decide) c74273aea5ebb4dec (by decide))

theorem c678484b9053f6429 : Universal (edge c63a7a7fe04763530) 31 :=
  ScoreSeed.by_scores ([cc9d8581745f1350d, c34498c5fe9449767] : List (Rule (edge c63a7a7fe04763530))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge c63a7a7fe04763530) (E:=edge c64e7fb63554532e6) (by decide) c38cb314cee2fb279 (by decide))

theorem c30835af6b6890abf : Universal (edge c5a1bdab3c000badf) 33 :=
  ScoreSeed.by_scores ([c185dd83e6cdee39a, ca9beb1d1487bcf41] : List (Rule (edge c5a1bdab3c000badf))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c5a1bdab3c000badf) (E:=edge c5670a799b1b1f9bb) (by decide) ca1d97766ae369d5e (by decide))

theorem c80b23c3dae29e859 : Universal (edge c47d7fbb75a0e591c) 35 :=
  ScoreSeed.by_scores ([c3cc007db780e4365, c8d495b5abc85f805, cd5a7e29df748ea75] : List (Rule (edge c47d7fbb75a0e591c))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c47d7fbb75a0e591c) (E:=edge cefb69f259a6c2ca5) (by decide) ca58857233a2811b2 (by decide))

theorem cbf7db7d1583dc7c9 : Universal (edge cfbf69b5202b5b332) 23 :=
  combine_pieces cfbf69b5202b5b332 cbab7a63602038363 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @c157d24a3bfad5c91) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cf50fccce000dcbfe : Universal (edge c0180fcdb6ed7c552) 26 :=
  by_window ([cbbe60a6a05fe5d6e, cc0a72e31b6b8e55a] : List (Rule (edge c0180fcdb6ed7c552))).get 26 0 12 (by decide) (by decide)

theorem s44r6t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 6 0) 41 :=
  SingleCatalog.placed _ cf23fa378f645d081 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce9705aebacc5df26) (by decide)

theorem c259b0b9ca0ff3358 : Universal (edge c247b355a39334604) 31 :=
  ScoreSeed.by_scores ([c5ca529dc14dc0e34, c5ecbf168f1c281d2] : List (Rule (edge c247b355a39334604))).get 31 13 16 (by decide) c05aed8c789dcfbf5

theorem cae6693918d9e21b8 : Universal (edge c5ec20cd77f955ddf) 33 :=
  ScoreSeed.by_scores ([cae0e69330f3a9108, c9b579dbc575f5c90] : List (Rule (edge c5ec20cd77f955ddf))).get 33 14 18 (by decide) c9493c3f6513c2eb0

theorem c21b2e73897972989 : Universal (edge c8cd944132c1627ab) 35 :=
  ScoreSeed.by_scores ([cf52bdacaa2c81acb, c1efcc027590c5347] : List (Rule (edge c8cd944132c1627ab))).get 35 15 19 (by decide) cd7d3a8fbce9a8305

theorem cfea6bb76b074a334 : Universal (edge c684650f79d9fe958) 22 :=
  combine_pieces c684650f79d9fe958 cfc51e6dbb96ac35c cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 4 (by exact @cb10c677538d47a0d) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c3eb2004169688e8d : Rule (edge c93343de9d1a4289a) :=
  labelled_rule c93343de9d1a4289a c506505ea77394bb5 ced4cdc018164c5d4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cd69bb3436dd08cab) (by decide) (by decide)

def c74f2ad3aed472475 : Rule (edge cad6bd82336be7b9e) :=
  labelled_rule cad6bd82336be7b9e c506505ea77394bb5 c2f04a5a315b43cc7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce110ea31484fc620) (by decide) (by decide)

def c0ee2e424a2485477 : Rule (edge c68c1fa8ef110527b) :=
  labelled_rule c68c1fa8ef110527b c506505ea77394bb5 c06529d8b9ed37082 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cdd902d34f584ae4c) (by decide) (by decide)

theorem ceba733248bcb29db : Universal (edge cb836a3b73ef362bd) 22 :=
  combine_pieces cb836a3b73ef362bd c4a5bd0a4b2d81358 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 4 (by exact @cc40b86c3ed886ec4) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c8b3abd59054f1af1 : Universal (edge c9428763be97c3062) 20 :=
  combine_pieces c9428763be97c3062 c1aaa574b100dfde7 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c73188e8e32277bef) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cebee21abc4ead3ff : Universal (edge c39027cf16df119e4) 38 :=
  by_window ([c37e2a50cb408d528, c1767ccaeb2de3bb8] : List (Rule (edge c39027cf16df119e4))).get 38 0 19 (by decide) (by decide)

theorem c5a5aa88d61b7cd7a : Universal (edge c09b78061c4cef287) 40 :=
  by_window ([c804a962e1be8e9aa, cb4ab002ea16f4d2c] : List (Rule (edge c09b78061c4cef287))).get 40 0 19 (by decide) (by decide)

theorem c2c8be08101f51976 : Universal (edge c7020a41d88e61879) 29 :=
  ScoreSeed.by_scores ([c99decd341a6c3e84, c880e84ae76951521] : List (Rule (edge c7020a41d88e61879))).get 29 12 15 (by decide) (PortOrder.turn_middle (D:=edge c7020a41d88e61879) (E:=edge c5cdc5b5443e8d474) (by decide) c193888fd48474386 (by decide))

theorem c8e980532318ca31b : Universal (edge cc1281ab4dce7335b) 31 :=
  ScoreSeed.by_scores ([ca982b9cc28856788, c0be71e4b96b3854b] : List (Rule (edge cc1281ab4dce7335b))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge cc1281ab4dce7335b) (E:=edge cf6be44fe2fad39eb) (by decide) c763d39a3a112f91c (by decide))

theorem c815eaab88b24cbb9 : Universal (edge c178e71ce8e22c7c4) 33 :=
  ScoreSeed.by_scores ([c53b44a449796336f, c7df9378b10a6713a, cf96f3ce0ba5b67a3] : List (Rule (edge c178e71ce8e22c7c4))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c178e71ce8e22c7c4) (E:=edge cf9862034749e50c5) (by decide) cdc4cb34cc59910ae (by decide))

theorem cc111f8ceca253e77 : Universal (edge c73b27422acd842cb) 35 :=
  ScoreSeed.by_scores ([c5849ae7ffe0c6810, c4489a3f06f30892c, c81027d89af7b3297] : List (Rule (edge c73b27422acd842cb))).get 35 15 18 (by decide) (PortOrder.turn_middle (D:=edge c73b27422acd842cb) (E:=edge c345ae72c4584c003) (by decide) c5ccb319ab6b5ccef (by decide))

theorem c7c3f38362ba0ceed : Universal (edge c549e7c43d2e2a1d8) 23 :=
  combine_pieces c549e7c43d2e2a1d8 c5e174cefc3211edc ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c2d5dbaef79b39fdd) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem s45r5t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c482a70ba389e1cb6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cbb5f9e19c4a9b623) (by decide)

theorem c383290b3cd3b0b21 : Universal (edge c29edca31e17ffc2e) 31 :=
  ScoreSeed.by_scores ([c1547f0efca3d85e7, c58d1c6be3768b56d] : List (Rule (edge c29edca31e17ffc2e))).get 31 13 16 (by decide) c71aa50c2234d3c78

theorem c2a45a18bbc3517fb : Universal (edge c7f68ed8236f56581) 33 :=
  ScoreSeed.by_scores ([c1db7bca6089f4eee, c77c24fd9f5f67acc] : List (Rule (edge c7f68ed8236f56581))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c7f68ed8236f56581) (E:=edge cb0559f617144f97b) (by decide) c6ef6e9f2c94405b4 (by decide))

theorem ce281c76d4f1e14ed : Universal (edge cddd47468db4c3b6b) 35 :=
  ScoreSeed.by_scores ([c6a6c586b1f2ae00e, ce47854bfdf763d18, c81d61900a292242f] : List (Rule (edge cddd47468db4c3b6b))).get 35 15 18 (by decide) c321cb3e3ad0f72aa

theorem c1c3bbb6d3b196b24 : Universal (edge cc9dcd6b2a1a4d5e8) 22 :=
  combine_pieces cc9dcd6b2a1a4d5e8 c667368ed80aa54a2 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c54a634628160f1cd) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def cc0d46574ba4384b4 : Rule (edge c2749f9959765d67c) :=
  labelled_rule c2749f9959765d67c c506505ea77394bb5 ccad21947ea1795ce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cf83ce0526fe0ecc4) (by decide) (by decide)

def c9bb6c464c37b925e : Rule (edge ca348063fec876f2f) :=
  labelled_rule ca348063fec876f2f c506505ea77394bb5 cc66f7970e28f46d2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cec560dd3573e1f2e) (by decide) (by decide)

theorem c9df77af2bbc6049e : Universal (edge c446ca70666ce9443) 26 :=
  by_window ([c4e4f9150d6596ff7, c2feb674fa73822df] : List (Rule (edge c446ca70666ce9443))).get 26 0 12 (by decide) (by decide)

theorem c4ce2f54cf81c8a53 : Universal (edge cce8b9326f73ebb54) 28 :=
  ScoreSeed.by_scores ([c6123eba9ca3c61bd, ce1ea9daecc91451a] : List (Rule (edge cce8b9326f73ebb54))).get 28 12 15 (by decide) c05ad0c63dfff04e5

theorem caaee18469133feef : Universal (edge c3fe2389354a2501e) 30 :=
  PortOrder.by_crossing ([c90d945ad76359e42, c5154e42cb2f9515b] : List (Rule (edge c3fe2389354a2501e))).get ([c4870f1d67827af20] : List (PortOrder.Rule (edge c3fe2389354a2501e))).get 30 15 (by decide) (by decide) (by decide)

theorem c544ecff6ad5c4f4e : Universal (edge cac03cb074ef57c62) 32 :=
  by_window ([c4f2a1a0c8263ad91, c119227f02d960249] : List (Rule (edge cac03cb074ef57c62))).get 32 0 16 (by decide) (by decide)

theorem c75ee462ea595bfb8 : Universal (edge cbf86097364660359) 34 :=
  by_window ([ca20497171ab2af02, cbc5f9adfd5cc8b1d] : List (Rule (edge cbf86097364660359))).get 34 0 16 (by decide) (by decide)

theorem c3a3e011355850528 : Universal (edge c9e3a3ed4fc9a848a) 36 :=
  by_window ([cb663bfac695fc9dd, c91bc970e8d8cef21] : List (Rule (edge c9e3a3ed4fc9a848a))).get 36 0 16 (by decide) (by decide)

theorem c9d542aee21e330ce : Universal (edge c1da13ad7749ce3a3) 38 :=
  by_window ([cd92b56108fa32ea6, c05920bdd4095befb] : List (Rule (edge c1da13ad7749ce3a3))).get 38 0 16 (by decide) (by decide)

theorem c7a9255f4149c8879 : Universal (edge c29522abef58e09c2) 16 :=
  by_window ([ca5c3ba65e72135eb, c8911294b22c99604, c0f7542d433800558] : List (Rule (edge c29522abef58e09c2))).get 16 0 8 (by decide) (by decide)

theorem cba49e1b34654912d : Universal (edge cc5fc4ad2e50f6376) 18 :=
  combine_pieces cc5fc4ad2e50f6376 cdb6375898a05e28d ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @cb382de7ef0cd0e61) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem s46r2t0 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c0658b5627471f947 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c7495732ec9dc53bb) (by decide)

theorem s46r3t0 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c0791b272b8afeed3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c736f1ca5dbbddeee) (by decide)

theorem c0a240c3ada8eaa65 : Universal (edge cc4001978e34f18dd) 37 :=
  by_window ([c20a079cfdb509b71, cd9ce068c6e8cf40d] : List (Rule (edge cc4001978e34f18dd))).get 37 14 0 (by decide) (by decide)

theorem cec6a7ea525e99ec7 : Universal (edge c7a82916e4c599249) 18 :=
  combine_pieces c7a82916e4c599249 cc474fad04253c4fe ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @cec20f41c3327a7d1) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem s46r1t1 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 1 1) 33 :=
  SingleCatalog.placed _ ce5142f439398e627 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c7435d24a7295a265) (by decide)

theorem s46r2t1 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c02c67f28eb51499f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cdc694adaba1bc926) (by decide)

theorem s46r0t2 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c6bccf61843999a6a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c3363e54cccaaf24d) (by decide)

theorem s47pruned (j e : ℕ) (small : 12+j<22) (enough : s47coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c8e5cb27eda418e17) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7c30dc279ff1c30f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cfb85e23e5d7196b4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9a3bde893cea0dcb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb0c75e410a9bdb1b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c85eb8ede4142f45a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c18eba14785ce0541) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca9719927765a0d84 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb0d35d150fd304c2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce8fce7766d129986 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c95bbf96991772fc6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cffacfdd805601b8e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c894b1ba42a8e36e0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1565b4c4e7f97d9b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cd70da25190f4ee3d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2ffe1be8f766a2d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cf5451eabacf2786f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce29b1ce69f361975 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c23ff027fd0fc091a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc3b54071c4477cf9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce4ff1e3c085a9a49) (by omega)

def c8e4332faf3491697 : Rule (edge c1db5260a2eb2f324) :=
  labelled_rule c1db5260a2eb2f324 c506505ea77394bb5 c8cffa0d77d51c1d6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c55c77a9226946237) (by decide) (by decide)

theorem c3e8d3702b4e690fd : Universal (edge c8fcb97eddc4804ef) 31 :=
  ScoreSeed.by_scores ([c404e2d09bc0b7d18, c76114a25501f1314] : List (Rule (edge c8fcb97eddc4804ef))).get 31 12 19 (by decide) (PortOrder.turn_middle (D:=edge c8fcb97eddc4804ef) (E:=edge c8798e2f12650ce87) (by decide) c0324a485185aa25c (by decide))

theorem cc08945f79eb99a85 : Universal (edge c5ea27d485351941d) 33 :=
  ScoreSeed.by_scores ([c4ec3a141a79512af, cc67755fc9bc0faf8, c260a74e0303433ee] : List (Rule (edge c5ea27d485351941d))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge c5ea27d485351941d) (E:=edge ca1e91bf9c0062650) (by decide) c68b208bcca5037e6 (by decide))

theorem c7a06eda05edf3fe2 : Universal (edge c4ebc20a1bb261d4b) 35 :=
  ScoreSeed.by_scores ([c3890c356372488a8, c606d05e7c95ad2df, c91c3d4215e499b13, c7991fb1e49dec9a7] : List (Rule (edge c4ebc20a1bb261d4b))).get 35 14 19 (by decide) (PortOrder.turn_middle (D:=edge c4ebc20a1bb261d4b) (E:=edge c5d741cb0639fcb56) (by decide) c50e6588ef7a8775e (by decide))

theorem ced347d986b854796 : Universal (edge c47e3052c7ec0c3d2) 24 :=
  combine_pieces c47e3052c7ec0c3d2 c2c6b5299d62ce22e caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 6 (by exact @ce4b92623c90117c4) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem s47r6t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c02b32a64bd0c1aa9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cb7516a96641cbe21) (by decide)

theorem c6ed8f339f3e8e57a : Universal (edge cabbaf58c32b4d76e) 18 :=
  ScoreSeed.by_scores ([ce380b57252cfd809, c7bde6280ea506b64, ca2a75bef0ffaf7f9] : List (Rule (edge cabbaf58c32b4d76e))).get 18 7 9 (by decide) (PortOrder.turn_middle (D:=edge cabbaf58c32b4d76e) (E:=edge cb89e256dfc369fec) (by decide) c147bf740c9229a4e (by decide))

theorem cd5307545ae95d331 : Universal (edge cee26e64770378a16) 20 :=
  combine_pieces cee26e64770378a16 cafaecc383201d927 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @cdf4051e2ffaa57a6) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c6d2ef8f73b4ee3eb : Universal (edge ca4e8cf53fd1b792f) 22 :=
  combine_pieces ca4e8cf53fd1b792f c4b9640dc9fe1193a caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c4603326e75ee281f) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c10a71820c021856e : Universal (edge c23c368aa5e03927d) 24 :=
  combine_pieces c23c368aa5e03927d c0e01746bd7359f62 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 6 (by exact @cc50977fea5d70e0c) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem s47r0t2 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 0 2) 34 :=
  SingleCatalog.placed _ c7ed18f262bb4b2bd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c8042e22990262ce2) (by decide)

theorem c21a09146f9de5deb : Universal (edge c7fa370b149390c34) 22 :=
  combine_pieces c7fa370b149390c34 cf4461e82c1791da7 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c9850e9e817bcc86a) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c3e93fc7ddf9e866b : Universal (edge c3f0ef14818b3e1b9) 23 :=
  ScoreSeed.by_scores ([caabbea0091e63848, c493042637d2eec3c, c83130d46f5389c3c] : List (Rule (edge c3f0ef14818b3e1b9))).get 23 6 11 (by decide) cfd9864ee1d9e96f1

theorem c227867212fde3f63 : Universal (edge c60dcc3cc187ed25b) 22 :=
  combine_pieces c60dcc3cc187ed25b ceca171e62d288079 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c26a15e756858adac) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem s48pruned (j e : ℕ) (small : 12+j<22) (enough : s48coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cc4ad592b83dc5504) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c274f179ed8e609a4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c01a18870afaab02c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c126a45bb7f14bc6e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c0a6597a41e53f736) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0d75d358b4f40f14 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c81ddc97b0ea7aba4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0cbf37bb8105160c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c21ce49c48084a520) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce201113a58904391 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c780eda918de4d08f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c092756cbcc86a6ba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cab547fe724af9af2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9ffe3fc1c6cdd5e5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf51a3b398154fabc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccb81712efeb11758 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb546f01610b1fe23) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccd86d1af521803a5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cba311f53bf51e5e8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca1ac06c79c3314fb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c8a6dae863020709d) (by omega)

theorem c30db3546f4d32185 : Universal (edge c15908ae6848d2539) 29 :=
  ScoreSeed.by_scores ([c77e877b1cf8f3d67, ca267b9cfed794982] : List (Rule (edge c15908ae6848d2539))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge c15908ae6848d2539) (E:=edge cd406d727ff82d461) (by decide) c8f71a34f41dc0154 (by decide))

theorem c828f05f5e5936af7 : Universal (edge c2a275066a0bc31f9) 31 :=
  ScoreSeed.by_scores ([c9cb6867c95e60ca2, caea97a684efbc22e] : List (Rule (edge c2a275066a0bc31f9))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c2a275066a0bc31f9) (E:=edge ce82958ea3625a8a1) (by decide) c270f27a34a55e925 (by decide))

theorem c3cb2470f26c888ef : Universal (edge c4793e191b54b1fbd) 33 :=
  ScoreSeed.by_scores ([cdea9560f80fffcc3, c61dbaee5a2f3395e, c294209527fb40ea9] : List (Rule (edge c4793e191b54b1fbd))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c4793e191b54b1fbd) (E:=edge c81ef3b5b5cf24d32) (by decide) cc5d3627f2d3801a9 (by decide))

theorem ce7fc560876397dcf : Universal (edge ccaf4843d8cecaca7) 35 :=
  ScoreSeed.by_scores ([c5586dfb5ffe4bae1, cb0619b93596b2a8f, ca622e0933d31ccbc] : List (Rule (edge ccaf4843d8cecaca7))).get 35 15 18 (by decide) (PortOrder.turn_middle (D:=edge ccaf4843d8cecaca7) (E:=edge cd37e5af9e18107e7) (by decide) c8e01e27278f38873 (by decide))

def c2206534d12485ece : Rule (edge c1f572f441ebd59fa) :=
  labelled_rule c1f572f441ebd59fa c4fc9adaad0428f7b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cba7a694662fc1e63) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5808fa32adfea482 : Universal (edge ca7ec749a52f42305) 23 :=
  combine_pieces ca7ec749a52f42305 c5e174cefc3211edc caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c2d5dbaef79b39fdd) (by exact @c834a1ebfbea65086) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

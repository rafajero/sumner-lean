import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c38b858e92810ce94 : Universal (edge c5e41758cdbbb02cc) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5e41758cdbbb02cc))).get ([c57391016856e8935] : List (PortOrder.Rule (edge c5e41758cdbbb02cc))).get 32 16 (by decide) (by decide) (by decide)

noncomputable def c3cde1b8ed64073e4 : PortOrder.Rule (edge ca50358152181b921) :=
  PortOrder.labelled ca50358152181b921 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb1451f0a81097b61 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cb1451f0a81097b61 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c3a973ffd20a92b20) (by exact @c7227043c9b76d235))
    c35007293a12b2ef5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca50358152181b921.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb1451f0a81097b61 c506505ea77394bb5) p)) (c35007293a12b2ef5 e.1) (c35007293a12b2ef5 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c4cd685e5daaf38b9 : Rule (edge cc74847346cb5a408) :=
  labelled_rule cc74847346cb5a408 c38ac9ada6cfaa718 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c23e79d009da722ba) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc5e2427ef02d73c5 : Rule (edge c190c0b3668904028) :=
  labelled_rule c190c0b3668904028 cce8d334436959708 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @ca5112303a07c4f3c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c36561abdc840429b : Universal (edge cb56c97521c119048) 31 :=
  ScoreSeed.by_scores ([caec352d0482d3e75, c2476ff0ebdb1a1fe] : List (Rule (edge cb56c97521c119048))).get 31 14 18 (by decide) (PortOrder.turn_middle (D:=edge cb56c97521c119048) (E:=edge c9041c9e43a6e1d58) (by decide) c9aed7f9fce3b412c (by decide))

theorem ce7f07ae78df92fbf : Universal (edge c85f7018ad45943f6) 33 :=
  ScoreSeed.by_scores ([c18ce3bed052b526c, c72e3a0fa803f2ebd, c1711d5ac6d53abf3] : List (Rule (edge c85f7018ad45943f6))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c85f7018ad45943f6) (E:=edge c0069e77c294f2144) (by decide) c608342568ed782ff (by decide))

theorem c240768596727c1b5 : Universal (edge c91080fc8515bc4d8) 35 :=
  ScoreSeed.by_scores ([c793eba6ac00e2739, c2af9a1a390ea440c, ce68fb73bef2e4ca4] : List (Rule (edge c91080fc8515bc4d8))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge c91080fc8515bc4d8) (E:=edge cc5ee497fd534c2d6) (by decide) ceca48e2ab241ba78 (by decide))

theorem c09b4672d66504c6b : Universal (edge c6c15d6f3dc24d823) 37 :=
  ScoreSeed.by_scores ([c334797e0c8704409, cae37152c977d5cf2, cc48e5634a02df74c, c2e0e3f16331a9b2c] : List (Rule (edge c6c15d6f3dc24d823))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge c6c15d6f3dc24d823) (E:=edge c5ba27c1b37708a7f) (by decide) cc1a98c65c2f12461 (by decide))

def cc06387842f5332a6 : Rule (edge cd6eab29d18b0e82a) :=
  labelled_rule cd6eab29d18b0e82a ccb6adbe6b00089ca c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    21 0 (by exact @cd7b89fe81f6a6029) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c51d53b53b5e4cc8f : Rule (edge cd6eab29d18b0e82a) :=
  labelled_rule cd6eab29d18b0e82a c506505ea77394bb5 c68e07e72e91afa78 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c325269de1126c74b) (by decide) (by decide)

theorem c3c352c3bc19db501 : Universal (edge c69fb38d1ea3da110) 20 :=
  by_window ([ccfcaac93c29a1825, cf7658067f6259ea7] : List (Rule (edge c69fb38d1ea3da110))).get 20 9 1 (by decide) (by decide)

theorem c025a9b04aa66db33 : Universal (edge cae54b5c3108f6363) 31 :=
  ScoreSeed.by_scores ([c6814e6b9241517f9, c7378029dba31a94b] : List (Rule (edge cae54b5c3108f6363))).get 31 14 17 (by decide) c9310d2c5064632a0

theorem ca1daf31cb1e5db98 : Universal (edge c83a0c51bf1afa694) 33 :=
  ScoreSeed.by_scores ([c8ea088a80d1d0eb3, c6e03a246fd9fe884] : List (Rule (edge c83a0c51bf1afa694))).get 33 15 19 (by decide) c5a9815b869992c90

theorem c055a6def1cf0d55c : Universal (edge c3b86caad46a1a2ca) 35 :=
  ScoreSeed.by_scores ([c5ab12c9ec91cce0d, ca0bb289a1333000d, c9c2559b8ebb0aa4a] : List (Rule (edge c3b86caad46a1a2ca))).get 35 16 19 (by decide) cca3948d5534703e9

theorem c2701b2654186a89d : Universal (edge cb003bf7cb1710f54) 37 :=
  ScoreSeed.by_scores ([cde5fcf0b37f16250, c29595e2f5f86d0d9, cf1bebdcabdee6b32, c20b4618aa7db5c26] : List (Rule (edge cb003bf7cb1710f54))).get 37 17 19 (by decide) c8786f3db16a17811

theorem c6f8c936c7aa41e46 : Universal (edge c26949ca8ed1d4098) 21 :=
  combine_pieces c26949ca8ed1d4098 c9c4d29da06de647b cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 9 (by exact @c915f7962654f40ad) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c6aca7d363b02b879 : Universal (edge c9848266894b4a806) 27 :=
  combine_pieces c9848266894b4a806 c7e19e72c8d6b7248 c64c3b569669177af ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @c4ea2f542128a7e6d) (by exact @ce0210bc8b73c4767) (by decide) (by decide)

theorem cf2f1741ab9a5f29d : Universal (edge c9fa57db209e5a1d9) 33 :=
  ScoreSeed.by_scores ([c7460a612726e4745, c50b5b23b86e3412a, c760e925ad936226e] : List (Rule (edge c9fa57db209e5a1d9))).get 33 15 19 (by decide) cc0c5f330c7dcc20f

theorem cf4645282afca8375 : Universal (edge c741624b7f30f64c0) 35 :=
  ScoreSeed.by_scores ([c5474977d406c19b9, cc040dcffad292fa5, ce9e5ddd6ea320020] : List (Rule (edge c741624b7f30f64c0))).get 35 16 19 (by decide) c904756dc18089d45

theorem cae4f80013e1558f8 : Universal (edge c8105f191ed34f140) 37 :=
  ScoreSeed.by_scores ([c7aaaccc81e9768c0, c32fc36d54873c6be, c052aedfef9779390, c5e297cb2ce4fc0b5] : List (Rule (edge c8105f191ed34f140))).get 37 17 19 (by decide) c29e6630d068271df

theorem ceac8c15225167548 : Universal (edge c79a0ae21c31226f9) 35 :=
  ScoreSeed.by_scores ([c8812c453dd736c59, c34eb49b0ff980669, c4c296a6c47b7a662] : List (Rule (edge c79a0ae21c31226f9))).get 35 16 19 (by decide) c001ff14da16ab4b0

def ce58ad745700eb47f : Rule (edge cdf84bd73fa936e43) :=
  labelled_rule cdf84bd73fa936e43 ca525f22b3d81e717 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8]).get
    13 0 (by exact @c0db4682da4ede2c4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb3dae67097672aa2 : Universal (edge cdc41437be20fe2d7) 17 :=
  by_window ([cae0d90df41d43aa4, cd62b9431a50a778f] : List (Rule (edge cdc41437be20fe2d7))).get 17 7 1 (by decide) (by decide)

theorem cb11f0231f599bd82 : Universal (edge c349a66d0597c48d6) 28 :=
  by_window ([c2630a73f29725213, ccafbe1d982c415c7] : List (Rule (edge c349a66d0597c48d6))).get 28 0 6 (by decide) (by decide)

def cbd56a985dded6959 : Rule (edge c06f65a8e8b2ca9c4) :=
  labelled_rule c06f65a8e8b2ca9c4 cd3cc3c8f048c8915 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 2 (by exact @cbec957c071cc3e6f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1632297637b70d36 : Rule (edge c7ecf5887b2cac1c7) :=
  labelled_rule c7ecf5887b2cac1c7 cd3cc3c8f048c8915 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @cbec957c071cc3e6f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c01b208840b674dd5 : Universal (edge c9300a5770e867702) 13 :=
  combine_pieces c9300a5770e867702 ca525f22b3d81e717 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    13 4 (by exact @c0db4682da4ede2c4) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ccf4528e3390c3616 : Rule (edge c5b851636421214b4) :=
  labelled_rule c5b851636421214b4 cde454d70ebc04b58 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @c303fc9f00b3a7f8a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3638cf5bd68ca2e4 : Universal (edge c534fd792b6a6c20a) 13 :=
  combine_pieces c534fd792b6a6c20a ca525f22b3d81e717 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    13 3 (by exact @c0db4682da4ede2c4) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c0690f36eb6c819b3 : Universal (edge c7440a67a44f0f4ef) 16 :=
  by_window ([c19c9b563bf857b60, cdcc7b0a481835621] : List (Rule (edge c7440a67a44f0f4ef))).get 16 8 0 (by decide) (by decide)

def cd23ff2268ce78fa4 : Rule (edge c679f5c10ee3c46a4) :=
  labelled_rule c679f5c10ee3c46a4 c76c3391bcc278365 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 2 (by exact @cb52bf98efd811d15) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c057d4ffbd9998a5b : Universal (edge cc2e8579b4ba3efb7) 20 :=
  by_window ([cb51c5cd0edd910b7, c6cfa3bc6e4570bfe] : List (Rule (edge cc2e8579b4ba3efb7))).get 20 0 10 (by decide) (by decide)

theorem c18c4e23eecc41339 : Universal (edge cfa5a357789f8d892) 22 :=
  by_window ([c9583abedf13dd7bd, c4ae6071e32938d06] : List (Rule (edge cfa5a357789f8d892))).get 22 0 11 (by decide) (by decide)

theorem c78153a4767e227ec : Universal (edge c44e7b850c17ea16c) 24 :=
  by_window ([c9dc978a50f3f1dfd, c15c5549ab377f5d2] : List (Rule (edge c44e7b850c17ea16c))).get 24 0 12 (by decide) (by decide)

theorem cdb12a69a0011b947 : Universal (edge c208fd5b5deef6aa4) 16 :=
  combine_pieces c208fd5b5deef6aa4 ce1e7bd076606f2f2 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c922e4977b9245eec) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c7da1f8e5c47519d4 : Universal (edge c9bc9c3ee3b7f2b4a) 18 :=
  combine_pieces c9bc9c3ee3b7f2b4a cbd3cc5fd6c3e5a35 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c8889816b8a8a1394) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c1ef98cf7a3707ad6 : Universal (edge c937735e6e34104cc) 13 :=
  LeafCertificates.relabel c937735e6e34104cc ca525f22b3d81e717 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c0db4682da4ede2c4) (by decide)

def c032f3dc4811fea30 : Rule (edge ca31b558eacfa46cb) :=
  labelled_rule ca31b558eacfa46cb c942545790093457b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3)]).get
    12 4 (by exact @c6aed8eb26096badf) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem ca4ef6e1c3bfe1dfd : Universal (edge cd2168987b331593a) 16 :=
  by_window ([ce0fd85f41d61a241, c22feaed248e6024c] : List (Rule (edge cd2168987b331593a))).get 16 0 8 (by decide) (by decide)

theorem c4d544cf731137321 : Universal (edge caa0d6ba91a31817d) 26 := by
  intro V _ R law room; exact single cb4fd537a541921f9 R law (by change 25≤_; omega)

theorem ca3a159370f4ec72a : Universal (edge cbf0a57286ac99aa4) 12 :=
  combine_pieces cbf0a57286ac99aa4 cf928ea669e1068fe c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @cc24390ce309d60d4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cbe104e435567be6e : Universal (edge c2658c7c529017485) 19 :=
  by_window ([cf05294674c79e881, ca263001629c15e70, ce040b6f57beb760e] : List (Rule (edge c2658c7c529017485))).get 19 8 0 (by decide) (by decide)

theorem cf9b3346b7b9b3ef6 : Universal (edge ced97795a3f6dc122) 17 :=
  by_window ([c230bb43e5b595353, c29cdfa37cb7f0b63, c488f9490c8dacc67] : List (Rule (edge ced97795a3f6dc122))).get 17 0 8 (by decide) (by decide)

theorem c922c26faf3b3b0e6 : Universal (edge c26e0f4fdc17675c5) 19 :=
  by_window ([c93af999990dd3056, c96354e63a90679d8, ca394c0b41a846afe] : List (Rule (edge c26e0f4fdc17675c5))).get 19 0 9 (by decide) (by decide)

def c3b0d6ba31a97b96b : Rule (edge c53340658fbe95e10) :=
  labelled_rule c53340658fbe95e10 c506505ea77394bb5 ca066344dd7afdbb9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbc689e3e868d22a2) (by decide) (by decide)

def cd9238be7d7a82c72 : Rule (edge cbdc88c11698f3ac5) :=
  labelled_rule cbdc88c11698f3ac5 c506505ea77394bb5 c7b47a90e20921d81 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c00d6a6e83c760d01) (by decide) (by decide)

theorem c3aa0fe57ca67fa79 : Universal (edge c50857cf2f06a29f1) 16 :=
  combine_pieces c50857cf2f06a29f1 c8cf54b66a1011bd3 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @c8c31fb76b2633472) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5dbbb2efe999d6d5 : Universal (edge c9da612cf2d1daec7) 19 :=
  ScoreSeed.by_scores ([cc61354b3d708a532, cf75afdbdb94913be, cd4d9b3fb7c995039, c4eda1f947ec3279c] : List (Rule (edge c9da612cf2d1daec7))).get 19 7 9 (by decide) cf8706bb769892252

def c008b7b66ae78ca4d : Rule (edge c686d776aa7ce9651) :=
  labelled_rule c686d776aa7ce9651 c506505ea77394bb5 c423a3229a65ed782 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cd9c800cd95976313) (by decide) (by decide)

theorem ca4106b21a18b25c4 : Universal (edge cba1bb0042c0ee987) 18 :=
  combine_pieces cba1bb0042c0ee987 cbd3cc5fd6c3e5a35 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @c8889816b8a8a1394) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c29e5ce89205ca951 : Universal (edge cbfaf5eff64b7d74d) 14 :=
  combine_pieces cbfaf5eff64b7d74d c7b47a90e20921d81 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @c00d6a6e83c760d01) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ce940c89cb934d0f9 : Universal (edge c37278ff69f9b991e) 22 :=
  by_window ([cf69556fd17121f1a, ce78949a31ab665c8] : List (Rule (edge c37278ff69f9b991e))).get 22 6 4 (by decide) (by decide)

theorem c77db081b8c436dac : Universal (edge c5d7999ce820b82ae) 24 :=
  by_window ([c1b0044931eb55ec3, c9427db77efdf86d0] : List (Rule (edge c5d7999ce820b82ae))).get 24 0 9 (by decide) (by decide)

def cdf90edd84deec01f : Rule (edge c801034137f2e54f9) :=
  labelled_rule c801034137f2e54f9 c506505ea77394bb5 c4f762079b1201e1a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cd2c097a1a48efac5) (by decide) (by decide)

theorem c396fb74f3256d0c3 : Universal (edge cb5c492fb611ea861) 12 :=
  combine_pieces cb5c492fb611ea861 cf928ea669e1068fe c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @cc24390ce309d60d4) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c97dd1d0bbefac496 : Rule (edge c269d36499d68ad80) :=
  labelled_rule c269d36499d68ad80 c506505ea77394bb5 cba7d8caebe43f1ac ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cd77a207e0f93bd5b) (by decide) (by decide)

def c6cd6fb46dff02056 : Rule (edge c24e01f24fd6dc593) :=
  labelled_rule c24e01f24fd6dc593 c506505ea77394bb5 c35f97462aca5ec36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cb184c02ab1ba6688) (by decide) (by decide)

def c379ea17452087662 : Rule (edge cd1f29d68afcdc436) :=
  labelled_rule cd1f29d68afcdc436 c506505ea77394bb5 cd5c54a0c1a92611b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cadf8c2bdda2b8cc0) (by decide) (by decide)

theorem ccbc65c88d509ea69 : Universal (edge c4f0a0029d13d2941) 20 :=
  by_window ([cf63186a6a7ff33bf, c2285c38f90b090c0, c073c15f9e63667ea] : List (Rule (edge c4f0a0029d13d2941))).get 20 1 9 (by decide) (by decide)

theorem c4b8bf982d73145d3 : Universal (edge c5b6959940f20ea2a) 18 :=
  ScoreSeed.by_scores ([c907c155ed0331d19, ce147e9037a534155, c1a2450028d9c7df1] : List (Rule (edge c5b6959940f20ea2a))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge c5b6959940f20ea2a) (E:=edge cbb3ddea897f25b1d) (by decide) cbff1a6e520547736 (by decide))

theorem ce314c87039b0afdf : Universal (edge c313279f6d6e25b93) 16 :=
  combine_pieces c313279f6d6e25b93 c8cf54b66a1011bd3 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @c8c31fb76b2633472) (by exact @c23283b870e88006f) (by decide) (by decide)

def cca606cd50966ccf6 : Rule (edge cf52e5ef3b1ee2c17) :=
  labelled_rule cf52e5ef3b1ee2c17 c506505ea77394bb5 c19ab7cca51f5f967 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c06e66912868e7dff) (by decide) (by decide)

theorem c113a8ca3373e5f89 : Universal (edge cb7d47a932e04f21e) 12 :=
  combine_pieces cb7d47a932e04f21e c19ab7cca51f5f967 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8]).get
    12 3 (by exact @c06e66912868e7dff) (by exact @c23283b870e88006f) (by decide) (by decide)

def c6368fe9d917d0b2a : Rule (edge cd6fb8952e465ed71) :=
  labelled_rule cd6fb8952e465ed71 c318e866e782d32cc c6860f8350ac80750 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @cc4125a6b63d93856) (by decide) (by decide)

def c525466943c501898 : Rule (edge cebd126fbae479617) :=
  labelled_rule cebd126fbae479617 c4781a4657d72e7b6 c6860f8350ac80750 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @cc4125a6b63d93856) (by decide) (by decide)

def c2da22482f2ab8598 : Rule (edge cd2c769f70304d31f) :=
  labelled_rule cd2c769f70304d31f c4781a4657d72e7b6 c47e7e6b9e78a3212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c55ea6ce60f07e835) (by decide) (by decide)

def cead70df186780604 : Rule (edge c46321daa037d31b8) :=
  labelled_rule c46321daa037d31b8 c506505ea77394bb5 c47e7e6b9e78a3212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c55ea6ce60f07e835) (by decide) (by decide)

def c2f180b8d2d77b23f : Rule (edge c5abc208eadbe19e0) :=
  labelled_rule c5abc208eadbe19e0 c318e866e782d32cc cf5ef1201280c0277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1]).get
    2 17 (by exact @cdc2b1b079392c4a9) (by exact @c02b88fb984087818) (by decide) (by decide)

def cc58d5f4a708390a5 : Rule (edge cfc24130867a3bf99) :=
  labelled_rule cfc24130867a3bf99 c4038fb9b25c265fd c33d5904af6eb907f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 15 (by exact @cc08c759421f57f75) (by exact @c32d11d2135dfb9e6) (by decide) (by decide)

def c3efd7ada9930b497 : Rule (edge cba16f3c860142b28) :=
  labelled_rule cba16f3c860142b28 c4038fb9b25c265fd c14ed244f65b151a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @c0089543774bd29b5) (by decide) (by decide)

def c9e134958bd3f5c10 : Rule (edge cf062b4782c26e389) :=
  labelled_rule cf062b4782c26e389 c333a878e83ea8d96 c14ed244f65b151a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c0089543774bd29b5) (by decide) (by decide)

def c2e84a5b1d88dd681 : Rule (edge c62f73e3b780ee5c4) :=
  labelled_rule c62f73e3b780ee5c4 c318e866e782d32cc c14ed244f65b151a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c0089543774bd29b5) (by decide) (by decide)

def cc10ebc660421f378 : Rule (edge cfa47746d72b8ad08) :=
  labelled_rule cfa47746d72b8ad08 c506505ea77394bb5 c071a178febd867e0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c5582e7b0601ec144) (by decide) (by decide)

def c53deb901ec686bd4 : Rule (edge c60bb6e84eaa0addb) :=
  labelled_rule c60bb6e84eaa0addb c4038fb9b25c265fd c8bbcb97ab9fe73c4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cfa4c193923ccb131) (by decide) (by decide)

theorem s6tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s6coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6a19cc5c958ef656) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c6a19cc5c958ef656))) (p:=8) (edge c2e18986bb6a172cc) {0} 3 ⟨s6labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge c2e18986bb6a172cc) {0} (by exact @cffd80ef1d684a78a)
    (by omega) (by decide) (fun h => by exact @s6pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cd83d24d7a2c84f66 : Universal (edge cc9d0cb8a54c65b00) 20 :=
  by_window ([cdae5cd3d734d39b7, c506aecafb390663c, ce4787aac999ae304, c3aadbbf3649d19b1] : List (Rule (edge cc9d0cb8a54c65b00))).get 20 0 10 (by decide) (by decide)

def caa0b7c050f6872fc : Rule (edge c0063e642775367d3) :=
  labelled_rule c0063e642775367d3 c23c160a343dda29e ced01f9c9b5c59624 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c9b8a4269e72ceaf0) (by decide) (by decide)

def c3fb6a0ee56e72f1f : Rule (edge c2c9e3bc804538b83) :=
  labelled_rule c2c9e3bc804538b83 c506505ea77394bb5 c4825fe9cec0b7bd5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ce4a0b7c4ecf0f755) (by decide) (by decide)

def c59ad3e9c98e83d1d : Rule (edge caa810bd72bf2f8d9) :=
  labelled_rule caa810bd72bf2f8d9 c506505ea77394bb5 ced9cd27067ee846a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c10236b1e06670f23) (by decide) (by decide)

theorem c74329eb6f914118a : Universal (edge c64aa4d915859d2c8) 19 :=
  LeafCertificates.relabel c64aa4d915859d2c8 c2e18986bb6a172cc ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cffd80ef1d684a78a) (by decide)

def ceede44c5f2b5b1be : Rule (edge c95db5e0185c2200b) :=
  labelled_rule c95db5e0185c2200b c506505ea77394bb5 c0185da79f2aaf14b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c7b7948655754d5b4) (by decide) (by decide)

theorem c89adb0df30b7fffe : Universal (edge cd52af4cdd91460e6) 16 :=
  by_window ([cca04977c0a300e48, cea3565c701f5e18b] : List (Rule (edge cd52af4cdd91460e6))).get 16 4 3 (by decide) (by decide)

def c532eee66f3c4e8ff : Rule (edge c7d12a2d41ecffa9f) :=
  labelled_rule c7d12a2d41ecffa9f c318e866e782d32cc cfb822fd9407456a5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c145ed83be27a039a) (by decide) (by decide)

def c18a9cc0831fc600e : Rule (edge c4eeacf4c40375f8a) :=
  labelled_rule c4eeacf4c40375f8a c318e866e782d32cc c607a884cafc2fb48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c005fd050e7aa17af) (by decide) (by decide)

def c76130adf3958147e : Rule (edge cb578b154ffca4c93) :=
  labelled_rule cb578b154ffca4c93 c23c160a343dda29e ce1e7bd076606f2f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @c3eac7d81e22cfc6b) (by exact @c922e4977b9245eec) (by decide) (by decide)

def cc9a25cac3af12717 : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 cdd343cf35368bb5e c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3)]).get
    16 4 (by exact @c89a4503add0d8ca7) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c3547c023cb0f88be : Rule (edge c9600e77c83bb3bb4) :=
  labelled_rule c9600e77c83bb3bb4 c318e866e782d32cc ce1b93ec524cd37e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 11), .inr (.inl 12)]).get
    2 20 (by exact @cdc2b1b079392c4a9) (by exact @c09de400418dea943) (by decide) (by decide)

def c5a406ed3dde76d79 : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 c318e866e782d32cc cbfe325657016cc90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 12), .inr (.inl 13)]).get
    2 22 (by exact @cdc2b1b079392c4a9) (by exact @ca24a5cd8bcac82c3) (by decide) (by decide)

def cde16a372b6afb66d : Rule (edge ccf6b599e82720d90) :=
  labelled_rule ccf6b599e82720d90 c23c160a343dda29e cbd3cc5fd6c3e5a35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    5 18 (by exact @c3eac7d81e22cfc6b) (by exact @c8889816b8a8a1394) (by decide) (by decide)

def c8df52fd8fcb794cf : Rule (edge c20517e386eb6972d) :=
  labelled_rule c20517e386eb6972d c506505ea77394bb5 c92c2747f5219a0d8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c8dabe8b4ed8a66c4) (by decide) (by decide)

def c0846073f53dbf6d4 : Rule (edge c37596ef27bac9591) :=
  labelled_rule c37596ef27bac9591 c506505ea77394bb5 c1f15cf5a04fb562e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c584279a77e354ab0) (by decide) (by decide)

def c0c4c74b2d7f44698 : Rule (edge c0c59805b8fe1411d) :=
  labelled_rule c0c59805b8fe1411d c506505ea77394bb5 c3c35d42e409aedaf ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c84877335322565eb) (by decide) (by decide)

def cc596cdd32b1ebe59 : Rule (edge cd78db94fea1a59e7) :=
  labelled_rule cd78db94fea1a59e7 c506505ea77394bb5 c52099fecb62c3fd8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c82d95f63ca97f77d) (by decide) (by decide)

def c7a83798edf9b159c : Rule (edge c1c2df4e77f9085c2) :=
  labelled_rule c1c2df4e77f9085c2 c506505ea77394bb5 ccf38316e03cf78df ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c871fa337b176fc0e) (by decide) (by decide)

def c16f70c45a5605a86 : Rule (edge ca3322ddf9a521679) :=
  labelled_rule ca3322ddf9a521679 c333a878e83ea8d96 c92c2747f5219a0d8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c8dabe8b4ed8a66c4) (by decide) (by decide)

def c24520df74b9dab72 : Rule (edge cca7317c7609d3f9a) :=
  labelled_rule cca7317c7609d3f9a c506505ea77394bb5 c35e8e964dd0338b2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c56e1dbc6bcc42ffb) (by decide) (by decide)

def c184a5cfb3e6f631e : Rule (edge c4e4e0a1e03da7379) :=
  labelled_rule c4e4e0a1e03da7379 c506505ea77394bb5 c1460d61fa34c5f79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cff668330e6afbe5f) (by decide) (by decide)

def cb802c7545beedceb : Rule (edge c6a11eff38a189cb9) :=
  labelled_rule c6a11eff38a189cb9 c506505ea77394bb5 c06a9f3165f373500 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c2e18df6a4be7639a) (by decide) (by decide)

def ccee80c7989dcb7a4 : Rule (edge c95f282e37bf27434) :=
  labelled_rule c95f282e37bf27434 c506505ea77394bb5 cd42fd0b0e1ccd20e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c56755319794a5ca3) (by decide) (by decide)

def c7df2ac0b721747af : Rule (edge c05eed4704eca4655) :=
  labelled_rule c05eed4704eca4655 c506505ea77394bb5 c383c54d82396f97e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c30f8a05872d33ba9) (by decide) (by decide)

def c4e8ef1093ec533c3 : Rule (edge c8ee1b251b136af15) :=
  labelled_rule c8ee1b251b136af15 c506505ea77394bb5 c80ac6893fc124f95 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cb68ad21b9d93056d) (by decide) (by decide)

def c9f157b2ade240cc2 : Rule (edge ced6eb7352d75cc33) :=
  labelled_rule ced6eb7352d75cc33 c23c160a343dda29e c927cb0b667b04fdf ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @cdff3f0aed8129e77) (by decide) (by decide)

def c4a28fec18387fbce : Rule (edge ced6eb7352d75cc33) :=
  labelled_rule ced6eb7352d75cc33 c506505ea77394bb5 ca72d3b6827406906 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c3b816155a0ece8c5) (by decide) (by decide)

def cda3a3195220e61dd : Rule (edge cacd85bb0b8b486dc) :=
  labelled_rule cacd85bb0b8b486dc c1728395d5b60798d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @ce9ea49d95badaed5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c66c905517a751eff : Rule (edge c83ac70284df2525c) :=
  labelled_rule c83ac70284df2525c c57af212c9ad4351f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @c7eaa630d16d1ab59) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd4b0fa52bda890f7 : Rule (edge c11015b07ac8e15b6) :=
  labelled_rule c11015b07ac8e15b6 c333a878e83ea8d96 c19cd01358dcda60b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @cf9f528e517208996) (by decide) (by decide)

def cad191645a8698958 : Rule (edge caa1a5272e3e1e791) :=
  labelled_rule caa1a5272e3e1e791 c4038fb9b25c265fd c19cd01358dcda60b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cf9f528e517208996) (by decide) (by decide)

def c26bc71e343e9518c : Rule (edge c1e9ea36f37ef6f71) :=
  labelled_rule c1e9ea36f37ef6f71 c23c160a343dda29e c19cd01358dcda60b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cf9f528e517208996) (by decide) (by decide)

def cf21ce97c827d3026 : Rule (edge c21476f6ec949543e) :=
  labelled_rule c21476f6ec949543e c333a878e83ea8d96 c35e8e964dd0338b2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c56e1dbc6bcc42ffb) (by decide) (by decide)

theorem s9tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s9coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ccf3d6688d8d1faec)) (p:=10) (edge c589135ff8ef2b045) {1} 3 ⟨s9labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c589135ff8ef2b045) {1} (by exact @c4bd374e89952bf46)
    (by omega) (by decide) (fun h => by exact @s9pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s9r5t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 5 0) 39 :=
  SingleCatalog.placed _ c57c489cb79b292f2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c08c4d69dd86c3cd1) (by decide)

noncomputable def cb049d69b37f5dd31 : PortOrder.Rule (edge ccc97d45b318aab76) :=
  PortOrder.labelled ccc97d45b318aab76 (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c63aa66a982e9324e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c63aa66a982e9324e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7df811c83217aaab) (by exact @c7227043c9b76d235))
    ccb9303d91618021b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccc97d45b318aab76.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c63aa66a982e9324e c506505ea77394bb5) p)) (ccb9303d91618021b e.1) (ccb9303d91618021b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd723cb533ee20899 : Universal (edge c2191cce1977f4a66) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2191cce1977f4a66))).get ([ce7ce14a2d47f28fa, c871df876a333b9d7] : List (PortOrder.Rule (edge c2191cce1977f4a66))).get 39 19 (by decide) (by decide) (by decide)

def c0985b124521bc775 : Rule (edge cdc72c5d2f5cf6419) :=
  labelled_rule cdc72c5d2f5cf6419 c506505ea77394bb5 c3db4e65cac1a506e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c644d104b88d3d2b3) (by decide) (by decide)

theorem c39c344a968c4b3bc : Universal (edge c45e22c9961d0b44b) 20 :=
  by_window ([cff5aafd4ae909492, c384d8f7a109f3eb4] : List (Rule (edge c45e22c9961d0b44b))).get 20 0 10 (by decide) (by decide)

theorem s12pruned (j e : ℕ) (small : 12+j<20) (enough : s12coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c45e22c9961d0b44b) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc56f8ef0b1c529f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c83aaeb60d422fe0f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caaf55ca079350d21 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf774a4360f9c5af8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c160cdfa81d2812f6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7d2aff348acaad66) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf2ff3bb98f2a991a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c600425e5d3817195) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccd912e9f64b84113 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5c1b23c09edcdb3c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb13e5202c536c143 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c30368292e664535d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c737ef8019f92b6b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0b01857a7bd83bdf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49a5bc18cccad98f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c656552341d643cd4) (by omega)

theorem c24053b62b5b1e35c : Universal (edge c6a813629ee11dfd2) 20 :=
  by_window ([cc0750c518b83a809, c65f4bfaad5061450] : List (Rule (edge c6a813629ee11dfd2))).get 20 0 10 (by decide) (by decide)

def c4e7ecd0b1da73c45 : Rule (edge c1bb1145945f7a8e8) :=
  labelled_rule c1bb1145945f7a8e8 c506505ea77394bb5 cf4d6ea2db44ccdda ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cca698e51cfa5bdae) (by decide) (by decide)

def cf47a43232d3ac7bb : Rule (edge cdb988f8beddd5e25) :=
  labelled_rule cdb988f8beddd5e25 c506505ea77394bb5 c349405e86a050fcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ca89de2e119d16f00) (by decide) (by decide)

def c4f7dcdf4190e3572 : Rule (edge cb98c164bdf59d50c) :=
  labelled_rule cb98c164bdf59d50c c333a878e83ea8d96 c4d40c0c9e5cebf50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cd96b754aefd5644d) (by decide) (by decide)

def cdc0e9fe51cb7b2f8 : Rule (edge cd245ad400ab06fbf) :=
  labelled_rule cd245ad400ab06fbf c318e866e782d32cc c349405e86a050fcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cdc2b1b079392c4a9) (by exact @ca89de2e119d16f00) (by decide) (by decide)

theorem c5cbcdbc5ea56e945 : Universal (edge c2cd775c37af3ca67) 18 :=
  by_window ([c744ac47829c11cb7, cd0d53791b4f4a5d8] : List (Rule (edge c2cd775c37af3ca67))).get 18 2 7 (by decide) (by decide)

def c43e7ffd7ab09f71e : Rule (edge c361008496fce562c) :=
  labelled_rule c361008496fce562c c333a878e83ea8d96 c349405e86a050fcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 15 (by exact @c23283b870e88006f) (by exact @ca89de2e119d16f00) (by decide) (by decide)

theorem c81943868d5939d9e : Universal (edge c53ceb4532f408bd7) 22 :=
  by_window ([cbcb82209ae1c8545, c751e3be2eee9c075, c699f8a373a82103c] : List (Rule (edge c53ceb4532f408bd7))).get 22 0 10 (by decide) (by decide)

def c5fd8ec92908b3b2f : Rule (edge c038e5862fd5ab00c) :=
  labelled_rule c038e5862fd5ab00c c333a878e83ea8d96 cea625ee6940a3e86 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @c19b56654a7d06d2d) (by decide) (by decide)

theorem cd98172d93b0e58ff : Universal (edge ce8159cb040556ba7) 18 :=
  by_window ([c4c38fe3822058c15, cdc538badae472869] : List (Rule (edge ce8159cb040556ba7))).get 18 0 9 (by decide) (by decide)

theorem c0c9281bdd9e00576 : Universal (edge c905f27c27605b867) 18 :=
  by_window ([c9801f8bf0169d9c6, c7988b128724dd881, ce2a5de2f4bacd40e] : List (Rule (edge c905f27c27605b867))).get 18 0 7 (by decide) (by decide)

def c907cb042ca984033 : Rule (edge c23007f2e61b168c1) :=
  labelled_rule c23007f2e61b168c1 c318e866e782d32cc c4a06acd45ac1343c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cbbdc9b42e98c653a) (by decide) (by decide)

def cc6a3b9a5ce588b61 : Rule (edge c9609221f639ccdb3) :=
  labelled_rule c9609221f639ccdb3 c333a878e83ea8d96 c4a06acd45ac1343c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cbbdc9b42e98c653a) (by decide) (by decide)

def ca11f4eb86899760b : Rule (edge cf365597b7fee12d8) :=
  labelled_rule cf365597b7fee12d8 c506505ea77394bb5 c4f7d4704acb9aa40 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cf103865c3799e3a9) (by decide) (by decide)

theorem s13pruned (j e : ℕ) (small : 12+j<20) (enough : s13coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c45e22c9961d0b44b) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc56f8ef0b1c529f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c83aaeb60d422fe0f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caaf55ca079350d21 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf774a4360f9c5af8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c160cdfa81d2812f6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7d2aff348acaad66) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf2ff3bb98f2a991a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c600425e5d3817195) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccd912e9f64b84113 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5c1b23c09edcdb3c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb13e5202c536c143 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c30368292e664535d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c737ef8019f92b6b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0b01857a7bd83bdf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49a5bc18cccad98f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c656552341d643cd4) (by omega)

theorem s14pruned (j e : ℕ) (small : 12+j<20) (enough : s14coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c45e22c9961d0b44b) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc56f8ef0b1c529f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c83aaeb60d422fe0f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caaf55ca079350d21 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf774a4360f9c5af8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c160cdfa81d2812f6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7d2aff348acaad66) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf2ff3bb98f2a991a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c600425e5d3817195) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccd912e9f64b84113 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5c1b23c09edcdb3c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb13e5202c536c143 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c30368292e664535d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c737ef8019f92b6b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0b01857a7bd83bdf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49a5bc18cccad98f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c656552341d643cd4) (by omega)

theorem s15pruned (j e : ℕ) (small : 12+j<22) (enough : s15coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c1c3430e0d6e6d3a9) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cffafb39b6cd3dcfb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6f9cf024f47c78c7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9af1b1b8bc3b5236 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c37457170bd37eb5e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8c5269fc4b88336b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c73b2e9cab10eac15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd6e9e2628121ea44 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c28a4ee6dc3f586db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c797193b3c0e429ae (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c444d71b635e8dc50) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a6df7544a2ba919 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @ca32ee729591362fa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8583e65daef54aa6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c2a75bee6a2802541) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cadac98f54b7943b6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c06cd52dd514d9e3c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c718630671c5c02c3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c2ed543f8a3b76e3a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca8686ef9dfeb4106 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cc8e818a4a492e230) (by omega)

theorem s15r0t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 0 0) 29 :=
  SingleCatalog.placed _ c7738d53ab22aa331 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c738520c43f3f870a) (by decide)

theorem s15r1t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 1 0) 31 :=
  SingleCatalog.placed _ cd40e58c98864cb87 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cd128a71b3c46cc70) (by decide)

theorem s15r2t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c1a282c2b92837fa7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cffdadebe5f948e8d) (by decide)

theorem s15r3t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 3 0) 35 :=
  SingleCatalog.placed _ cf78e1bfd80b6b74f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c87b9216745a3761a) (by decide)

theorem s15r4t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 4 0) 37 :=
  SingleCatalog.placed _ c78017daa0b9d4c96 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd2a2d56584480973) (by decide)

theorem s15r5t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 5 0) 39 :=
  SingleCatalog.placed _ c83c8d1e62f3eb7ec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5902afa01104efa8) (by decide)

noncomputable def c64fd8bb7a05ee36c : PortOrder.Rule (edge ce4b1d279fc56f84a) :=
  PortOrder.labelled ce4b1d279fc56f84a (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c20cbb2dbb86454f0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c20cbb2dbb86454f0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c02767639024669eb) (by exact @c7227043c9b76d235))
    ccb9303d91618021b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce4b1d279fc56f84a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c20cbb2dbb86454f0 c506505ea77394bb5) p)) (ccb9303d91618021b e.1) (ccb9303d91618021b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s15r0t1 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 0 1) 31 :=
  SingleCatalog.placed _ cc3ca20434379fa64 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc22976000ae068a4) (by decide)

theorem s15r1t1 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 1 1) 33 :=
  SingleCatalog.placed _ c30417d2bc3578ae5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cbe9341a7cac0f0f8) (by decide)

theorem s15r2t1 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 2 1) 35 :=
  SingleCatalog.placed _ c3afa68dbc25c128a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cc18ec745961c1785) (by decide)

theorem s15r3t1 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 3 1) 37 :=
  SingleCatalog.placed _ ca54ce5a1966141bc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c810e52f3d1669fcf) (by decide)

theorem c7e6d138ed30a7748 : Universal (edge c9dc831f8650a4003) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9dc831f8650a4003))).get ([cae9d475c86fc6563, cc236cd1d781a787c] : List (PortOrder.Rule (edge c9dc831f8650a4003))).get 39 19 (by decide) (by decide) (by decide)

theorem s15r0t2 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 0 2) 33 :=
  SingleCatalog.placed _ cd009f5cd230d9bf1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c45807f8a7911f0f3) (by decide)

theorem s15r1t2 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 1 2) 35 :=
  SingleCatalog.placed _ ceec4223cbbf17487 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c63b64bf2e2f2028e) (by decide)

theorem s15r2t2 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 2 2) 37 :=
  SingleCatalog.placed _ c77f8d099961a63e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cf080885e3758cd2e) (by decide)

theorem s15r0t3 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 0 3) 35 :=
  SingleCatalog.placed _ c78c42d77b2016d81 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c7b792d8f04173f37) (by decide)

theorem cdeb93d3db8c6e7db : Universal (edge ca6e5cda45d87cc8e) 30 :=
  LeafCertificates.relabel ca6e5cda45d87cc8e c7738d53ab22aa331 ([2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 4, 5]).get false (by decide) (by decide) (by exact @c738520c43f3f870a) (by decide)

theorem s16r0t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c733d430da75a704e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cd0f456845c831fad) (by decide)

theorem s16r1t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 1 0) 31 :=
  SingleCatalog.placed _ cadb00f671d61aa32 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c78b9082b4e1a37d4) (by decide)

theorem s16r2t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c0765165e4b16ef1d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cc69212ff32762a06) (by decide)

theorem s16r3t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 3 0) 35 :=
  SingleCatalog.placed _ cc9a5027ac077d291 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2b9d7bfd31c7668b) (by decide)

theorem s16r4t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 4 0) 37 :=
  SingleCatalog.placed _ c0f4e73c5ad79ae27 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c420ef74ca424c418) (by decide)

theorem s16r0t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c39ba9cb734630c30 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c33589eee8087ecfb) (by decide)

theorem s16r1t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c15e951b39d51184b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf62d0ecaf9e3a526) (by decide)

theorem s16r2t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 2 1) 35 :=
  SingleCatalog.placed _ c78bdbf1e81a6e530 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cc33905d577839417) (by decide)

theorem s16r0t2 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c283ca23b3d22ba35 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cc5ffab916566ad06) (by decide)

theorem s17r0t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 0 0) 29 :=
  SingleCatalog.placed _ c733d430da75a704e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cd0f456845c831fad) (by decide)

theorem s17r1t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 1 0) 31 :=
  SingleCatalog.placed _ cadb00f671d61aa32 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c78b9082b4e1a37d4) (by decide)

theorem s17r2t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c0765165e4b16ef1d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cc69212ff32762a06) (by decide)

theorem s17r3t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 3 0) 35 :=
  SingleCatalog.placed _ cc9a5027ac077d291 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2b9d7bfd31c7668b) (by decide)

theorem s17r4t0 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 4 0) 37 :=
  SingleCatalog.placed _ c0f4e73c5ad79ae27 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c420ef74ca424c418) (by decide)

theorem s17r0t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 0 1) 31 :=
  SingleCatalog.placed _ c39ba9cb734630c30 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c33589eee8087ecfb) (by decide)

theorem s17r1t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 1 1) 33 :=
  SingleCatalog.placed _ c15e951b39d51184b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf62d0ecaf9e3a526) (by decide)

theorem s17r2t1 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 2 1) 35 :=
  SingleCatalog.placed _ c78bdbf1e81a6e530 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cc33905d577839417) (by decide)

theorem s17r0t2 : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true 0 2) 33 :=
  SingleCatalog.placed _ c283ca23b3d22ba35 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cc5ffab916566ad06) (by decide)

theorem s18pruned (j e : ℕ) (small : 12+j<22) (enough : s18coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cfb65226eb0e7151b) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c39d97fca582cb076 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c4d585c9fee6d7e40) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb37a94d70b64f391 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c05936ed1aed493da) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c46b9fdc3a5cbebfb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7ea31adf6ffd9d24) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5bbfc860a9fee6b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c6de7515886614342) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccaacb2dec8e72cb4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c71bf222ab0bce9cf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4306416c06b002ee (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cc483d7e1e10f0b91) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c68ef455f8b1a34e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cc67825ae9621f7aa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce41a9d091c38e6d1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c27cc2bb39b9a0d01) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccd9c7160e087cb55 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c1f1ff886c7103d78) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c895485ff7e1ffaeb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c883ef466e97c10ed) (by omega)

theorem s18r0t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c32d6cf5ecb249391 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c001a644b2a0be6c5) (by decide)

theorem s18r1t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c41443124a8848f1f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c98da9b4717e776ef) (by decide)

theorem s18r2t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c142faca0aae5e590 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c34de7a912d3d1f9b) (by decide)

theorem s18r3t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 3 0) 35 :=
  SingleCatalog.placed _ ca26321a3df73c16a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c49488229f4c00024) (by decide)

theorem s18r4t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 4 0) 37 :=
  SingleCatalog.placed _ c7599cc4ba1065458 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cf3aeb552ced33037) (by decide)

theorem s18r5t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 5 0) 39 :=
  SingleCatalog.placed _ c4f42cee5fec65978 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd1017b229e980d1f) (by decide)

noncomputable def ce05d1fda54752e89 : PortOrder.Rule (edge c780109b73ff0f0d0) :=
  PortOrder.labelled c780109b73ff0f0d0 (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce1075fb1c680f253 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce1075fb1c680f253 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca4714620f0e503cb) (by exact @c7227043c9b76d235))
    ccb9303d91618021b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c780109b73ff0f0d0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce1075fb1c680f253 c506505ea77394bb5) p)) (ccb9303d91618021b e.1) (ccb9303d91618021b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s18r0t1 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c8173fd9c54e53962 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c0839a078c6e3d5b5) (by decide)

theorem s18r1t1 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c8ac280b21b7d5dca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cb7e15103ec84ccfd) (by decide)

theorem s18r2t1 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cb69229bbc3ee94f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c48c3b741fecaa27f) (by decide)

theorem s18r3t1 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 3 1) 37 :=
  SingleCatalog.placed _ c424245a2a9daafef (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c6a032387ea3ccb94) (by decide)

theorem cba17abf717f8d56f : Universal (edge cd02511b377cfa42c) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd02511b377cfa42c))).get ([c78d0c74040145b61, c120448e26787dc8c] : List (PortOrder.Rule (edge cd02511b377cfa42c))).get 39 19 (by decide) (by decide) (by decide)

theorem s18r0t2 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 0 2) 33 :=
  SingleCatalog.placed _ cc17a3c9e3a692983 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c36652c6f8007c9d8) (by decide)

theorem s18r1t2 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 1 2) 35 :=
  SingleCatalog.placed _ c79752645f0b8ba09 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c2184241e2556d1a5) (by decide)

theorem s18r2t2 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 2 2) 37 :=
  SingleCatalog.placed _ ca0b285e781984d6a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c7c154fb1ccb4793d) (by decide)

theorem s18r0t3 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 0 3) 35 :=
  SingleCatalog.placed _ c642de4ea65344696 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c914ba1eaea926bc3) (by decide)

theorem cda971b846fb74541 : Universal (edge c1ee757ea4eb6cbf4) 21 :=
  ScoreSeed.by_scores ([c9d2ad27a0e8494a6, cddd138d907ab67ed] : List (Rule (edge c1ee757ea4eb6cbf4))).get 21 9 12 (by decide) (PortOrder.turn_middle (D:=edge c1ee757ea4eb6cbf4) (E:=edge ce34753610e93df15) (by decide) c1aa9c0068e7e668d (by decide))

theorem s19pruned (j e : ℕ) (small : 12+j<21) (enough : s19coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c1ee757ea4eb6cbf4) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd65a06c0c65bc0dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c352f59afea87fe11) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7ab2c7a34dc16310 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c130a96b8f24ed480) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6b5f2c0fda9374b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c47692da1ec519ab3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6790d2dae3defd2b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb1a2d4645823267a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c59267eb382d6af66 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c61831a06e63c6ce8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9ec200029b1ee7f6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2d24fd0ccc958e7e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c75c79adcd764a70f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ccde26ea724cd43b5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c585cc591a8ddab39 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cda2e4c03d9447961) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3a9c20a49a3f8785 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c3e8528faa0a55761) (by omega)

theorem s19r0t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 0 0) 29 :=
  SingleCatalog.placed _ cdded49ff8987272c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c2ed0c32a9820b3bf) (by decide)

theorem s19r1t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c3c12307c1818cfa5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cff64eee51da45134) (by decide)

theorem s19r2t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 2 0) 33 :=
  SingleCatalog.placed _ ca94ad8ba230aa308 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c136c84942428090f) (by decide)

theorem s19r3t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c340a592a89e0609c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4b29807ea462f4f6) (by decide)

theorem s19r4t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 4 0) 37 :=
  SingleCatalog.placed _ cce0837e41c27f046 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9b0e2aebefb8105b) (by decide)

theorem s19r5t0 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 5 0) 39 :=
  SingleCatalog.placed _ c5cba3cfdd4f02e8e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb7689232cce2c585) (by decide)

theorem s19r0t1 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 0 1) 31 :=
  SingleCatalog.placed _ ce3b8f07820a204ba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c44b5b52892504535) (by decide)

theorem s19r1t1 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 1 1) 33 :=
  SingleCatalog.placed _ ca5df482a6ebb1474 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c80cf232c7651f5aa) (by decide)

theorem s19r2t1 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cebb7c82718b04afa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c952c0afb5a997a91) (by decide)

theorem s19r3t1 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 3 1) 37 :=
  SingleCatalog.placed _ ce045631c4abebce6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cc6e3868c34cf240a) (by decide)

theorem s19r0t2 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c2231c2118939a7f1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ce7ba4753c6d158ab) (by decide)

theorem s19r1t2 : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true 1 2) 35 :=
  SingleCatalog.placed _ c618793e9c21acc54 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cbbc0315f3868b5d3) (by decide)

theorem c9bd0d696e64a108c : Universal (edge c711bdb2353d34815) 20 :=
  ScoreSeed.by_scores ([c708a8fb8e2c521e0, c86f676fdb121d2b3] : List (Rule (edge c711bdb2353d34815))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c711bdb2353d34815) (E:=edge c31c808964d389c2a) (by decide) ca8b1c65143560643 (by decide))

theorem ccefd9bfa93644ef1 : Universal (edge cac5cdc0298bd6acc) 30 :=
  LeafCertificates.relabel cac5cdc0298bd6acc c32d6cf5ecb249391 ([2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 4, 5]).get false (by decide) (by decide) (by exact @c001a644b2a0be6c5) (by decide)

theorem c30876b28851a3487 : Universal (edge cb6e1647574a31c83) 20 :=
  combine_pieces cb6e1647574a31c83 c6ae7a28c4eb8f36d ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 4 (by exact @c278a59912e614b08) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c64a4dabd41f66eb3 : Universal (edge c7a209c4e529e5ee6) 22 :=
  combine_pieces c7a209c4e529e5ee6 ca22c1777c45fd563 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12]).get
    22 4 (by exact @c6823c542372c23b6) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c42c8d491ea659b3c : Universal (edge c6accc095fa8c4730) 24 :=
  by_window ([c600b29ff32e5c870, c1fe51fabaf471f40, c7dd0496ee02a39cb] : List (Rule (edge c6accc095fa8c4730))).get 24 0 12 (by decide) (by decide)

def cb0a7d1fc30c07512 : Rule (edge cbafae4f2c228a9ec) :=
  labelled_rule cbafae4f2c228a9ec c506505ea77394bb5 cc3ecbd0ffdac8c2f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c1b525813bab987d6) (by decide) (by decide)

theorem s20r0t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 0 1) 31 :=
  SingleCatalog.placed _ c82f1ca41eb263cd6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c439e781ffe42457e) (by decide)

theorem s20r1t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 1 1) 33 :=
  SingleCatalog.placed _ c2e0c0cad2f53fac1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca5ee0ae974d52bcf) (by decide)

theorem s20r2t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 2 1) 35 :=
  SingleCatalog.placed _ c93cb29503d04687c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c692df5e54010f48f) (by decide)

theorem s20r0t2 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 0 2) 33 :=
  SingleCatalog.placed _ cef9d956adfcba375 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cedde064b59c6b3b8) (by decide)

theorem s21r0t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c82f1ca41eb263cd6 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c439e781ffe42457e) (by decide)

theorem s21r1t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c2e0c0cad2f53fac1 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca5ee0ae974d52bcf) (by decide)

theorem s21r2t1 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 2 1) 35 :=
  SingleCatalog.placed _ c93cb29503d04687c (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c692df5e54010f48f) (by decide)

theorem s21r0t2 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 0 2) 33 :=
  SingleCatalog.placed _ cef9d956adfcba375 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cedde064b59c6b3b8) (by decide)

theorem cbd74a9119f2c21a2 : Universal (edge c8f2090c8773cd074) 30 :=
  LeafCertificates.relabel c8f2090c8773cd074 cdded49ff8987272c ([2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 4, 5]).get false (by decide) (by decide) (by exact @c2ed0c32a9820b3bf) (by decide)

def c118f91741d9b1cd5 : Rule (edge ca40c8897f75ff71b) :=
  labelled_rule ca40c8897f75ff71b c4038fb9b25c265fd cdd996fb7208bfbb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cc9f06b14ae278a85) (by decide) (by decide)

def cf08c0c3145585779 : Rule (edge c977bab12b29fff7c) :=
  labelled_rule c977bab12b29fff7c c23c160a343dda29e cdd996fb7208bfbb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cc9f06b14ae278a85) (by decide) (by decide)

def c4b83999a05f49895 : Rule (edge c81b63ff804dc8837) :=
  labelled_rule c81b63ff804dc8837 c610b7f39ce6e06a1 cdd996fb7208bfbb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @cc9f06b14ae278a85) (by decide) (by decide)

theorem c9aa2ee87cb74f0cd : Universal (edge cb360f84607801e9a) 26 :=
  by_window ([c2453ed040d33de7f, cff64ead4d2c1dd09, c80a8c367a4ed67e6] : List (Rule (edge cb360f84607801e9a))).get 26 0 11 (by decide) (by decide)

def c4bc63dafff13b7a0 : Rule (edge c1094746c0b0361ed) :=
  labelled_rule c1094746c0b0361ed c8fc51f7eb37c7936 cdd996fb7208bfbb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @cc9f06b14ae278a85) (by decide) (by decide)

theorem s22r0t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 0 1) 31 :=
  SingleCatalog.placed _ cea2b02eef00d9f44 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c24a2b97e95221fbd) (by decide)

theorem s22r1t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 1 1) 33 :=
  SingleCatalog.placed _ cad17512ba6b41278 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cddea8f3421428e22) (by decide)

theorem s22r2t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 2 1) 35 :=
  SingleCatalog.placed _ cf162d708f64f1f68 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cd1e4a469b07fdca8) (by decide)

theorem s22r0t2 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 0 2) 33 :=
  SingleCatalog.placed _ c4af74ea12235dcb3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c0909ae5df554c339) (by decide)

theorem s23r0t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 0 1) 31 :=
  SingleCatalog.placed _ cea2b02eef00d9f44 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c24a2b97e95221fbd) (by decide)

theorem s23r1t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 1 1) 33 :=
  SingleCatalog.placed _ cad17512ba6b41278 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cddea8f3421428e22) (by decide)

theorem s23r2t1 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cf162d708f64f1f68 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cd1e4a469b07fdca8) (by decide)

theorem s23r0t2 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c4af74ea12235dcb3 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c0909ae5df554c339) (by decide)

theorem s24pruned (j e : ℕ) (small : 12+j<22) (enough : s24coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cbd3f94cc220e7a6c) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c441eaad3585d70d8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cd5b861145632b37e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6b8782e37076f63b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c3d61fb190830432b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb7993632ca8440e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cee48d8d98cc636d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc902be42e07fdc9b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c360ff1ae0804c0db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce788419efb47da18 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cc9e8e348d6564e58) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cff21ea2ba614f854 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c30e1d6fc24685bb6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c386326124c7ed127 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c225e9021474c01f6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ee7797782dc5401 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ccdcf4bc9d319110d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c420fe49d5aea08e7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb93b3771fb592791) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c15dfa9667d437e16 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c1c6ef2847e3e3726) (by omega)

theorem s24r0t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c7dc30c9306f098aa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c6923288140eb92d6) (by decide)

theorem s24r1t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c42403cbbdb66b040 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c27ffe561bb8f876b) (by decide)

theorem s24r2t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c9dc690e6dcec60b9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ca1957cb97ebe4c14) (by decide)

theorem s24r3t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c706cc5bafb1a3360 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cd4fbb2c55253dc2d) (by decide)

theorem s24r4t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 4 0) 37 :=
  SingleCatalog.placed _ c4b2a4501590d7ce6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5395211007ab3da1) (by decide)

theorem c00099eaf09328158 : Universal (edge c79a9fe3fe2e07844) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c79a9fe3fe2e07844))).get ([cef7d267e5081e0b8, c64fa0118b2399669] : List (PortOrder.Rule (edge c79a9fe3fe2e07844))).get 39 19 (by decide) (by decide) (by decide)

theorem c56b745da0dbe6b96 : Universal (edge c765f93266db13b53) 18 :=
  LeafCertificates.relabel c765f93266db13b53 c20cbb2dbb86454f0 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c02767639024669eb) (by decide)

theorem s24r0t1 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c815b7f403bef8842 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cbcd0698c09c9d008) (by decide)

theorem s24r1t1 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c51d051933ff13d54 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ceb0d74db3c98127c) (by decide)

theorem s24r2t1 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cfc0f4588d00df420 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c99bd3e71c0a9528e) (by decide)

theorem s24r3t1 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 3 1) 37 :=
  SingleCatalog.placed _ c483cd921821273f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c7a4bd3a900d82d6b) (by decide)

noncomputable def c01948c0d89e3ab94 : PortOrder.Rule (edge c8ea6ba05c19b227a) :=
  PortOrder.labelled c8ea6ba05c19b227a (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cce91237435d3f560 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cce91237435d3f560 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c516c53b4f1b29dcc) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8ea6ba05c19b227a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cce91237435d3f560 c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s24r0t2 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c558f41897f3ddf18 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c9e75fa15d1bfe363) (by decide)

theorem s24r1t2 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 1 2) 35 :=
  SingleCatalog.placed _ cede3711c06357c31 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cfc2bb154d611b69c) (by decide)

theorem s24r2t2 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 2 2) 37 :=
  SingleCatalog.placed _ ca82829115df94c6e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c0899ef85d6a2e305) (by decide)

theorem s24r0t3 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 0 3) 35 :=
  SingleCatalog.placed _ cd3c14abfbcee35b0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c068514045a69314f) (by decide)

theorem ccff7f6ff52c5d743 : Universal (edge c4338381d8aff4486) 21 :=
  ScoreSeed.by_scores ([c0825c6b5ca73ede8, cf89192b5874ffb5f] : List (Rule (edge c4338381d8aff4486))).get 21 9 10 (by decide) c8878e58b93160ac8

theorem s25pruned (j e : ℕ) (small : 12+j<21) (enough : s25coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4338381d8aff4486) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c38c43c5f2de18033 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cb1082fab25298771) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7af632f1f44daa90 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cc768499b480a2763) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb26de1c602c6f006 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c21d8b03a1d98e07a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6e9279ea05d0a381 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c2531a25444f6bd6a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c08216445827e8fb2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cbcbcfd02deb14125) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4bec77dced841fa5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c66bbcea5cf401625) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c22933bd29e62d187 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c375cd74df10df5f9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c015c6155749b883c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c7e84366c84179981) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c30ca1789e424bd57 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ccf4a41b83740f263) (by omega)

theorem s25r0t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 0 0) 29 :=
  SingleCatalog.placed _ ca925825b7c928a1f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c313e385a6dbee31f) (by decide)

theorem s25r1t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 1 0) 31 :=
  SingleCatalog.placed _ cf55534ce1c70eaf4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c09e1ae9583b1ead1) (by decide)

theorem s25r2t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 2 0) 33 :=
  SingleCatalog.placed _ caafe8cb91029b9fc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9e49a3b32838bf87) (by decide)

theorem s25r3t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 3 0) 35 :=
  SingleCatalog.placed _ ca4b8152b5d3bc0e3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c8f9310ad0ee6540f) (by decide)

theorem s25r4t0 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 4 0) 37 :=
  SingleCatalog.placed _ cab4d200a524041d3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c3de67a4935bc4465) (by decide)

theorem c1ac1bdf8f244fbc3 : Universal (edge c001cd02ceb9cba96) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c001cd02ceb9cba96))).get ([ca8622f1147e2d6d5, cf5bf1323a3113dd8] : List (PortOrder.Rule (edge c001cd02ceb9cba96))).get 39 19 (by decide) (by decide) (by decide)

theorem s25r0t1 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 0 1) 31 :=
  SingleCatalog.placed _ cc148e2912db7c1c2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c28abcb536ee41808) (by decide)

theorem s25r1t1 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 1 1) 33 :=
  SingleCatalog.placed _ cbb11a530cbbbbd77 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc30418cbc25c3b82) (by decide)

theorem s25r2t1 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 2 1) 35 :=
  SingleCatalog.placed _ c6a8303f0916577a7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cbe081109c3f2115f) (by decide)

theorem s25r3t1 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 3 1) 37 :=
  SingleCatalog.placed _ c66d88a30cd8a09e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cb0cb86922c83604f) (by decide)

theorem s25r0t2 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c545eacfbc26d9db8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c0e0c29ab5f2abfd1) (by decide)

theorem s25r1t2 : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true 1 2) 35 :=
  SingleCatalog.placed _ cdcd4a2fbe790978a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c4ac1bad1524832f4) (by decide)

theorem c01bc79ae3dc6841c : Universal (edge c2c959c43180b9a71) 14 :=
  combine_pieces c2c959c43180b9a71 c9f92b8c721cb06d1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @c68135df548ab6eb0) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem s26pruned (j e : ℕ) (small : 12+j<20) (enough : s26coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce698bd8a80ca3a8e) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5c3635450d88ff3c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c75a1fac2b77a279c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c095aba18f9e291d5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ccdc9e6cc2abc6dec) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c242f6e52feaa4bca (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c3eb9541d3ea9077a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7dc30c9306f098aa (Sum.elim (Option.elim · 2 ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([3, 4, 5]).get) false (by decide) (by decide) (by exact @c6923288140eb92d6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7794c8ae595f9b28 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cd4ec3f45a4b20f97) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c98ded2348eb81883 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cbb54f0138dd3f4eb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ef39829798ba0f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cfdaaea07c17c2f0c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c64f07dac15a4611c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2fd2323c2be7d045) (by omega)

def c30155137e99904a2 : Rule (edge c00b1a30da68c93f8) :=
  labelled_rule c00b1a30da68c93f8 c506505ea77394bb5 c8e090634c3e3b467 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c92298e214d3ace6b) (by decide) (by decide)

def c295143288947de40 : Rule (edge c457b5b1d416396f5) :=
  labelled_rule c457b5b1d416396f5 c6908af8c87dfe9b6 c6ae7a28c4eb8f36d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c278a59912e614b08) (by decide) (by decide)

def c642c8d681270d7e4 : Rule (edge c3ba6c7ed883c8228) :=
  labelled_rule c3ba6c7ed883c8228 c333a878e83ea8d96 cc531cd430a192b5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cb600129dadb8cf53) (by decide) (by decide)

def c53d10605fbdc895b : Rule (edge c3ba6c7ed883c8228) :=
  labelled_rule c3ba6c7ed883c8228 c506505ea77394bb5 c98a2d6070c4914dd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c65e550147de54f4e) (by decide) (by decide)

theorem c7b8bb114ff116f15 : Universal (edge c1f452eea28d06712) 18 :=
  by_window ([c8e29e5d29f64ef49, c838da33da759ee92, c1552bb6a5518e647] : List (Rule (edge c1f452eea28d06712))).get 18 0 8 (by decide) (by decide)

def c33852e0173664251 : Rule (edge cc03f0b320da8b8fe) :=
  labelled_rule cc03f0b320da8b8fe c23c160a343dda29e c9f92b8c721cb06d1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c68135df548ab6eb0) (by decide) (by decide)

def ca596bcac791b98ad : Rule (edge c07763c8a8beba289) :=
  labelled_rule c07763c8a8beba289 c610b7f39ce6e06a1 c9f92b8c721cb06d1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @c68135df548ab6eb0) (by decide) (by decide)

theorem c16240bf351cf2f27 : Universal (edge c9807b9b66ba22740) 20 :=
  by_window ([c7bbfa684e5694889, ca91dca279a8a437c, c538c7425bbdfd9ba] : List (Rule (edge c9807b9b66ba22740))).get 20 0 8 (by decide) (by decide)

theorem cbf63e7ab0218fa9b : Universal (edge cff654abcf2d3338e) 14 :=
  combine_pieces cff654abcf2d3338e c2a170f378c25928b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9]).get
    14 2 (by exact @c7a1c049247166a39) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c56b19a7e0cf635ce : Universal (edge c62ac75b7d23f6f7b) 18 :=
  by_window ([c4c90d99954929435, c67808d65c1887eb3] : List (Rule (edge c62ac75b7d23f6f7b))).get 18 0 9 (by decide) (by decide)

theorem ce7158f223d6abf2c : Universal (edge cc5f456627f2f5731) 14 :=
  combine_pieces cc5f456627f2f5731 c9f92b8c721cb06d1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @c68135df548ab6eb0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4c0ece1d2821e4fa : Universal (edge c5a82fd754ddec8d5) 20 :=
  by_window ([c929d6b17f4e56510, cf1a7186232bbeb89, cfba5f294a93254ff] : List (Rule (edge c5a82fd754ddec8d5))).get 20 0 8 (by decide) (by decide)

theorem c8c636aa5141807ad : Universal (edge cc48aa8d368a5d3a6) 18 :=
  ScoreSeed.by_scores ([c86d2ebca0548ec64, ce83c164ee899ac29] : List (Rule (edge cc48aa8d368a5d3a6))).get 18 7 11 (by decide) (PortOrder.turn_middle (D:=edge cc48aa8d368a5d3a6) (E:=edge c4efcaa18978d2c1a) (by decide) c92e80fd08f9287c2 (by decide))

theorem cf9372eaf452b50f6 : Universal (edge ce17d36affd25403c) 11 :=
  LeafCertificates.relabel ce17d36affd25403c c3db4e65cac1a506e ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10]).get false (by decide) (by decide) (by exact @c644d104b88d3d2b3) (by decide)

theorem c904e19d7e24dbe83 : Universal (edge cd29aaa4e28d5ac3b) 17 :=
  combine_pieces cd29aaa4e28d5ac3b c834b0d2521586d31 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    17 6 (by exact @c6bda1124e00a2061) (by exact @c7997240998929960) (by decide) (by decide)

def c21a45963e72391ec : Rule (edge c0b3775ac9a0867e2) :=
  labelled_rule c0b3775ac9a0867e2 c37a3f7a4002dc987 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c383b52e3e7b10f4f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c609bf9fbcbaa6bce : Universal (edge c84e880ccf1d94675) 23 :=
  combine_pieces c84e880ccf1d94675 c96a4c29b3c8592a4 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 10 (by exact @c6ebbd482c5335f7e) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c768402fbf0e41faa : Universal (edge cff54ade383b2acde) 14 :=
  LeafCertificates.relabel cff54ade383b2acde c2a170f378c25928b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c7a1c049247166a39) (by decide)

def cbff729b0ee4304a6 : Rule (edge cea6692591df14c67) :=
  labelled_rule cea6692591df14c67 c735342d732d905db c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @ceeceb0b26f18b105) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c22c0bcea1167a1c8 : Rule (edge c4925931941876c50) :=
  labelled_rule c4925931941876c50 cd006e57af613364c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c8a11c51ba5a6c264) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s30tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s30coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c9a2f05b087a0f332))) (p:=2) (edge c339d8496bcfa9d55) {1} 3 ⟨s30labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c339d8496bcfa9d55) {1} (by exact @cfb899334b60b2eaa)
    (by omega) (by decide) (fun h => by exact @s30pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s30r0t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c9a2f05b087a0f332 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c88c7557a4e359f03) (by decide)

theorem c8b79e99e96be3693 : Universal (edge c8fe1cb693f1cb9f1) 33 :=
  ScoreSeed.by_scores ([c66aef29731672475, ccade3f74cb3b87f4] : List (Rule (edge c8fe1cb693f1cb9f1))).get 33 12 18 (by decide) c17be8d66ab09eb9d

theorem ce9be0128e5895ec9 : Universal (edge cfc9ecb610f1c119e) 22 :=
  combine_pieces cfc9ecb610f1c119e c0e9b2fec2a2f1403 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @cbed6814aaeb1795a) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c92f54ba0b39973ef : Rule (edge cffb7e3cb6ad4bf2c) :=
  labelled_rule cffb7e3cb6ad4bf2c c6bcb3ebbcc0b1d2e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @cebc70263b244901e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4efdf464fc7d1282 : Rule (edge ce79217ca34e5e2b6) :=
  labelled_rule ce79217ca34e5e2b6 ce888f3cafea04c84 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    24 0 (by exact @cddbe875a72e88c07) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3eaf0584eb41f68f : Universal (edge c1d0a5ce3e737cf8a) 26 :=
  by_window ([c499f8d46715585ce, c9c0baf7fe1883248] : List (Rule (edge c1d0a5ce3e737cf8a))).get 26 0 9 (by decide) (by decide)

theorem s30r0t1 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 0 1) 31 :=
  SingleCatalog.placed _ cc57efa02fdb0d43f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cba61f09a138b55d1) (by decide)

def cfe3b9d76c8412a53 : Rule (edge c14e8e26fea08bca6) :=
  labelled_rule c14e8e26fea08bca6 c0a8086ac1dac5b92 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c6f116ab93e267c5e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c34020280d7d1eb26 : Rule (edge cf7b4b187cddf0585) :=
  labelled_rule cf7b4b187cddf0585 c155168cf10682b89 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c1730727bd9848bef) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cabbecbb403ed06c7 : Universal (edge ca2fe92346e638599) 21 :=
  by_window ([c0b5579dea05ebc67, ce473d24e9d0fd336] : List (Rule (edge ca2fe92346e638599))).get 21 8 0 (by decide) (by decide)

def cf6d577d4ebad7242 : Rule (edge cf77ca607f9d2a3b9) :=
  labelled_rule cf77ca607f9d2a3b9 ca4f1d4bdece65406 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    22 6 (by exact @cbdee13e8bd55188d) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c35b0846022721c9c : Rule (edge c42047de86a802b57) :=
  labelled_rule c42047de86a802b57 c506505ea77394bb5 cc7608ce4d0845e79 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cfb902488ed68b829) (by decide) (by decide)

def c278ae1c99bb36485 : Rule (edge c131a271f6d404c95) :=
  labelled_rule c131a271f6d404c95 c506505ea77394bb5 c82b7407b93019569 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cf48283a960f82dd3) (by decide) (by decide)

def ca34c474042e4b764 : Rule (edge c42047de86a802b57) :=
  labelled_rule c42047de86a802b57 ca4f1d4bdece65406 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @cbdee13e8bd55188d) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def cacc42b1768b5259a : Rule (edge cbc821605987204f0) :=
  labelled_rule cbc821605987204f0 c506505ea77394bb5 c355e48db3eee35cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c0c9c1c051b607917) (by decide) (by decide)

def c3fd9a8ea0900139f : Rule (edge cbc821605987204f0) :=
  labelled_rule cbc821605987204f0 c0bafb197db550891 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c3f10d30d3ec05688) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdfad3daf7e8a6a42 : Rule (edge c983fa9c0dff7eefe) :=
  labelled_rule c983fa9c0dff7eefe c506505ea77394bb5 c9150b05f346f9931 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9efe4cd265c3677a) (by decide) (by decide)

def c20c679375115cd0d : Rule (edge c983fa9c0dff7eefe) :=
  labelled_rule c983fa9c0dff7eefe c3e3224a556142756 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c080a11b229788f36) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0be56d304f926a86 : Universal (edge ce37c9c1d01647fd3) 20 :=
  by_window ([c8e5ecfdbc6149913, c8f6df749acb9fa8d] : List (Rule (edge ce37c9c1d01647fd3))).get 20 8 0 (by decide) (by decide)

def c274db9dee5f816a0 : Rule (edge c7ccd9bfd75cee5a8) :=
  labelled_rule c7ccd9bfd75cee5a8 c8e84ac8037ec7b48 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 3), .inr (.inl 4)]).get
    22 5 (by exact @c72e346191ae13c86) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c78e36e0b751635d2 : Universal (edge c74434ed0c4f554f1) 22 :=
  combine_pieces c74434ed0c4f554f1 ce94d505594324843 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    16 10 (by exact @cf7ff53d06c7a0a8e) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem s31tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s31coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ced6d5771dba5c9ca)) (p:=6) (edge c35741875202b3598) {1} 3 ⟨s31labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c35741875202b3598) {1} (by exact @c60b2a683e6ca44d2)
    (by omega) (by decide) (fun h => by exact @s31pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c64b5521ac6c679ff : Rule (edge ce958035e5d86f5ac) :=
  labelled_rule ce958035e5d86f5ac c506505ea77394bb5 cf57d1efbdb61f8ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb82d948534ba4544) (by decide) (by decide)

def c7922d914f066ff3c : Rule (edge c8d9ea30a502935e2) :=
  labelled_rule c8d9ea30a502935e2 c4781a4657d72e7b6 c1163a38705ad976b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c3fb4e2423cb26191) (by decide) (by decide)

theorem ca3116968117c7b86 : Universal (edge c0b1b60cc0bc4bfa7) 15 :=
  combine_pieces c0b1b60cc0bc4bfa7 c9b1cc3d97f830b19 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @cf8ce7dc020be2b7a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cfed6736de6fd3360 : Universal (edge c5607a92330ea54c1) 19 :=
  LeafCertificates.relabel c5607a92330ea54c1 c0e9b2fec2a2f1403 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11]).get true (by decide) (by decide) (by exact @cbed6814aaeb1795a) (by decide)

theorem cae6ac17594a65c06 : Universal (edge cc003172c0ee08c04) 22 :=
  combine_pieces cc003172c0ee08c04 c8b37cb758fec85a8 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 8 (by exact @cd4e54fbc847ad49e) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def ccd7e58281adabf87 : Rule (edge c149549a256df120b) :=
  labelled_rule c149549a256df120b c4781a4657d72e7b6 c3c8f23944a11a396 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @cb3ffb00a86442351) (by decide) (by decide)

def c1831de628190974e : Rule (edge c149549a256df120b) :=
  labelled_rule c149549a256df120b c506505ea77394bb5 c340b7b0eaf39c449 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9ab741c3dc79a7cc) (by decide) (by decide)

def c2d24ebddef565b9f : Rule (edge cc2d0c5c074e9a1fa) :=
  labelled_rule cc2d0c5c074e9a1fa c4781a4657d72e7b6 cd6965123fbbbdb1e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @ce84d81049a395a36) (by decide) (by decide)

def cfc5ec6dd6c70cd90 : Rule (edge c614cfc68f3872366) :=
  labelled_rule c614cfc68f3872366 c0dcc7c0da8732274 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c787623f1d4952622) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf1480eda592b7d19 : Universal (edge c37bea29d9dd98365) 20 :=
  combine_pieces c37bea29d9dd98365 ca3c42e4ee9e4c68c ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11]).get
    18 8 (by exact @c76e0253178118827) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem ca56a5f70aceea996 : Universal (edge c8bf140c5de9acbda) 16 :=
  combine_pieces c8bf140c5de9acbda c48950417bd94af79 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 6 (by exact @c68c7b4378bb67c63) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c796458e4595482b9 : Rule (edge c90386858da001593) :=
  labelled_rule c90386858da001593 c506505ea77394bb5 cc81d72a1711bd08d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c70f771b619db6513) (by decide) (by decide)

def c9271dcdecb982244 : Rule (edge c5bf2cb847ba62f6b) :=
  labelled_rule c5bf2cb847ba62f6b c4781a4657d72e7b6 cfe75e2a965f9f8cb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @ce7e21e6cafc3d21e) (by decide) (by decide)

theorem c0c26d0df732a37db : Universal (edge ca7b793ad766d64ce) 19 :=
  combine_pieces ca7b793ad766d64ce c93f72153cb94f978 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    16 8 (by exact @c9c30cb994db2333e) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem ceb4dd352b0e13d1f : Universal (edge c38c448d3b36890d9) 14 :=
  combine_pieces c38c448d3b36890d9 c07670688523ca919 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @cf5bcc19a1323d682) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cd7282b447b6a6db3 : Universal (edge c7a6e4408eddf37d6) 20 :=
  combine_pieces c7a6e4408eddf37d6 c6fd2eb157d4e3705 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11]).get
    17 8 (by exact @c325c1b1376959eb2) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem cfcf1a83fa1ee1794 : Universal (edge caf062d8c601c8e5a) 14 :=
  LeafCertificates.relabel caf062d8c601c8e5a c07670688523ca919 ([0, 1, 2, 3, 4, 6, 7, 8, 9, 5]).get false (by decide) (by decide) (by exact @cf5bcc19a1323d682) (by decide)

theorem c5c41e76c87ed36af : Universal (edge c97b3119974ce3766) 12 :=
  combine_pieces c97b3119974ce3766 c63ab3e7fed651959 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    11 3 (by exact @c011d042ad0cedf24) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ca583b26ed1841850 : Universal (edge c49a5dcb4aedf5eed) 11 :=
  LeafCertificates.relabel c49a5dcb4aedf5eed c63ab3e7fed651959 ([1, 2, 0, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c011d042ad0cedf24) (by decide)

theorem cf5447829fea0dddc : Universal (edge c2bcec9a3c36cd604) 23 :=
  by_window ([c9672b6a7e216a0cc, cc38aa3560bd8ef07, c0e71f7bd6ca0fa1a] : List (Rule (edge c2bcec9a3c36cd604))).get 23 1 10 (by decide) (by decide)

def c9143e1dde172285a : Rule (edge c1a519ca8edad9e3a) :=
  labelled_rule c1a519ca8edad9e3a c4781a4657d72e7b6 c0ed6469c8814d59b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @c271d2360f0a019bc) (by decide) (by decide)

def c0a87a38a076a80c3 : Rule (edge c1a519ca8edad9e3a) :=
  labelled_rule c1a519ca8edad9e3a c506505ea77394bb5 c8438445b97aa5b89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c88c0e585da274625) (by decide) (by decide)

theorem ce4aefae5a9baa3df : Universal (edge c695c2b79b6552458) 15 :=
  combine_pieces c695c2b79b6552458 cb425748fb4890963 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    15 3 (by exact @c0079b7bd686a78cb) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1f1b163bc094e317 : Rule (edge ce32184f634ed8f37) :=
  labelled_rule ce32184f634ed8f37 c4781a4657d72e7b6 c561702f4ed7aeff9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @ce1856ab56db6709e) (by decide) (by decide)

theorem cc27cc735048013e2 : Universal (edge ce812bd8408ce6813) 22 :=
  by_window ([c80ef0759da33824e, c29326a01ea692fb9, c3b349dd76f2111a5] : List (Rule (edge ce812bd8408ce6813))).get 22 1 10 (by decide) (by decide)

theorem c9d6b425fcb3d30cc : Universal (edge cda3c8e7c3df8c05d) 15 :=
  ScoreSeed.by_scores ([c188b1eb74a05b8fe, cd29f6f2f79fc7c59, c2112932ef3da0507] : List (Rule (edge cda3c8e7c3df8c05d))).get 15 5 7 (by decide) c46e773812e026fb0

noncomputable def cd58ad5572592ed6d : PortOrder.Rule (edge c7f25a70412818429) :=
  PortOrder.labelled c7f25a70412818429 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0b05aa3b96df34d5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c0b05aa3b96df34d5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0c26879a84d394bb) (by exact @c7227043c9b76d235))
    c3d5dc57bd2320c5c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7f25a70412818429.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0b05aa3b96df34d5 c506505ea77394bb5) p)) (c3d5dc57bd2320c5c e.1) (c3d5dc57bd2320c5c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c80a230c6dc45ecc0 : Rule (edge c7e3c5afb8684fa61) :=
  labelled_rule c7e3c5afb8684fa61 c37136000b37c90f1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @caaf171dd6741a3ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c284d8265081299e3 : Universal (edge cdd97d587af39d816) 21 :=
  combine_pieces cdd97d587af39d816 c96a4c29b3c8592a4 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 8 (by exact @c6ebbd482c5335f7e) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c65bda7a5584041d1 : Rule (edge c41d359ba132bcc9e) :=
  labelled_rule c41d359ba132bcc9e ccdb1d42109d40aee c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @c81d48cf987fc2780) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce3a516bef9f3296b : Rule (edge cf8dedcbf1f856e09) :=
  labelled_rule cf8dedcbf1f856e09 cd03ebcd72e13749c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c6c82cb15a610a7f7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c55d9419c70dbd97e : Rule (edge ce134da8f0739bac8) :=
  labelled_rule ce134da8f0739bac8 c6aef21bb4d7d1cf8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c944c5435b279647d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c04d197abdb35671b : Universal (edge cbfc68e464fccf534) 21 :=
  combine_pieces cbfc68e464fccf534 c46210527af71971b c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 8 (by exact @c2520423f3279299b) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem s36tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s36coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c859c51c0fc0ba3c5))) (p:=2) (edge c982dcffe89ee5711) {1} 3 ⟨s36labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c982dcffe89ee5711) {1} (by exact @cdd34b2d12163b14b)
    (by omega) (by decide) (fun h => by exact @s36pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cea5713a9e6426b07 : Universal (edge c2156f26585c789a3) 33 :=
  ScoreSeed.by_scores ([c3662f181f9aaaac9, cce355ca1079acf2a] : List (Rule (edge c2156f26585c789a3))).get 33 14 18 (by decide) ca0ecd50aa1e75ec7

theorem c6f641546fb682041 : Universal (edge c59edf5a6abb6510a) 20 :=
  combine_pieces c59edf5a6abb6510a c0e9b2fec2a2f1403 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @cbed6814aaeb1795a) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c971d23309fbb5858 : Rule (edge c21e46da64288e29e) :=
  labelled_rule c21e46da64288e29e c898e54780edd4ab7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @cb88abe0150ee8392) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccccf08eb2df0ddf3 : Rule (edge c757737daa955aa8a) :=
  labelled_rule c757737daa955aa8a c2cb2d6ab982ca968 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    24 0 (by exact @ce277a981ed156a4b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2cab98574df656bf : Rule (edge c757737daa955aa8a) :=
  labelled_rule c757737daa955aa8a cf1a524e8f9747743 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    22 8 (by exact @c9b8306c2dbd04c46) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def ca62942f0dbec146c : Rule (edge c6774589e04945057) :=
  labelled_rule c6774589e04945057 cf1a524e8f9747743 c24ffee5d32aab04e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    22 9 (by exact @c9b8306c2dbd04c46) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem cb221f28869ca63e9 : Universal (edge ca7baefac8e32bf24) 33 :=
  ScoreSeed.by_scores ([ca15ca1cae53bba30, c726cfec9e8298e91] : List (Rule (edge ca7baefac8e32bf24))).get 33 14 18 (by decide) c1a82b483ddfc25aa

def cd1daa88426529f72 : Rule (edge c7157c27535ed5e62) :=
  labelled_rule c7157c27535ed5e62 c917eb4930b6a7da2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c3f399c101cc54d8d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8a7bde960672094b : Rule (edge c0b753d1b0ee86daf) :=
  labelled_rule c0b753d1b0ee86daf c506505ea77394bb5 ca32d0baef0536b07 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c3f0cc47110c2294a) (by decide) (by decide)

theorem c3fd9e8d265fd0267 : Universal (edge c1116cac881849225) 22 :=
  combine_pieces c1116cac881849225 cf1a524e8f9747743 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c9b8306c2dbd04c46) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cabc0fee24a5a1b48 : Rule (edge c1b125dcf41ad76cb) :=
  labelled_rule c1b125dcf41ad76cb c0e99db7ed5f8a6b9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c8fab4b0a17c4f18a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c11709ee546898e54 : Rule (edge c9be8f33fd60cdbfb) :=
  labelled_rule c9be8f33fd60cdbfb c3ad074632ed51ab9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c0f9666f44f05f8df) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s36r2t2 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 2 2) 37 :=
  SingleCatalog.placed _ c06a2b91609a8cedc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c1088a8b8e84d8386) (by decide)

theorem c18a121e693d71bd2 : Universal (edge c2684730051782354) 20 :=
  combine_pieces c2684730051782354 ce94d505594324843 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    16 8 (by exact @cf7ff53d06c7a0a8e) (by exact @ca50dab52ff141f32) (by decide) (by decide)

noncomputable def cb7bc987c0cedc589 : PortOrder.Rule (edge c0a48e5326d6a6a5b) :=
  PortOrder.labelled c0a48e5326d6a6a5b (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5f37b9a302613d11 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c5f37b9a302613d11 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c056838da812873fc) (by exact @c7227043c9b76d235))
    c2d4c11455e1eb546 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0a48e5326d6a6a5b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5f37b9a302613d11 c506505ea77394bb5) p)) (c2d4c11455e1eb546 e.1) (c2d4c11455e1eb546 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c96e1163f11b68d9d : PortOrder.Rule (edge ca4c8f11c9f8e02e1) :=
  PortOrder.labelled ca4c8f11c9f8e02e1 (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c0d1fe7ba4e276842 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c0d1fe7ba4e276842 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ca9304f1cc171c951) (by exact @c7227043c9b76d235))
    c6a61f30c42212bf0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca4c8f11c9f8e02e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c0d1fe7ba4e276842 c506505ea77394bb5) p)) (c6a61f30c42212bf0 e.1) (c6a61f30c42212bf0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

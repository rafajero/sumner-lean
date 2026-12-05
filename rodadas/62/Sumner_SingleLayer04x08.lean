import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x09
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer03x05

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c355f2fdfb5704a0a : Rule (edge c0ae2db9b27b12abb) :=
  labelled_rule c0ae2db9b27b12abb cd14a6ea4eedfba65 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c2f1a8fff36558699) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdc89b11fd919cb5b : Rule (edge ceaa33dc9d58064fd) :=
  labelled_rule ceaa33dc9d58064fd ca8ae4f3a44362875 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c3cb672639a1f7073) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c724b42b73260b62b : Rule (edge cef1a083b8ffad7f5) :=
  labelled_rule cef1a083b8ffad7f5 cd33a70e0913ca4d9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c24e0a8b966fee9f4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce257311e7d3d1234 : Rule (edge c2bace745ad1049ea) :=
  labelled_rule c2bace745ad1049ea c506505ea77394bb5 c35061eaa1634d971 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cb4d0725896476111) (by decide) (by decide)

def c86eaac13e8897c60 : Rule (edge cb61b00cc9eb67493) :=
  labelled_rule cb61b00cc9eb67493 c5a24a6b34c03e923 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c4d82c39132980311) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1957eac443f9466c : Rule (edge c3985d3a73448cb44) :=
  labelled_rule c3985d3a73448cb44 c506505ea77394bb5 c04397e4efe1480f8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cbddf4487db389078) (by decide) (by decide)

def c5a95a21eadedef52 : Rule (edge c26af474c4c081179) :=
  labelled_rule c26af474c4c081179 c9c1bd67908043674 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c253624ff97912444) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c75af381c5aeecae6 : Rule (edge cc8927eee46669040) :=
  labelled_rule cc8927eee46669040 c46e3e44e5815d857 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cd1183e2cea3e731e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfa3b051109e6d9c1 : Rule (edge c67f923d1ac9619eb) :=
  labelled_rule c67f923d1ac9619eb c0455642a088b5294 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ce48e0bfc2367de28) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce8b0bcf880ab017c : Rule (edge ce5d950cbcc79f4cf) :=
  labelled_rule ce5d950cbcc79f4cf c6545af6aee8d73c7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c9de29472755d99e6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8334564c6b85b8cd : Rule (edge c0bc12ef44ced6392) :=
  labelled_rule c0bc12ef44ced6392 c90835d27d78ed98d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c231e92021e62c561) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c24ebcd5ca8da4a39 : Rule (edge cc41363786ce8c3c1) :=
  labelled_rule cc41363786ce8c3c1 c2a424721994cf4fd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c6ce6e2d0dd1ea568) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1cf67b38105c8065 : Rule (edge c3f9a7c5d5538be6b) :=
  labelled_rule c3f9a7c5d5538be6b cd1c93f89e131125b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @ca9e4bb0be5ed968b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c70a8a65a2bd28284 : Rule (edge cb9a8957b411afdaf) :=
  labelled_rule cb9a8957b411afdaf cd388ad6fadaa161a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cac90d2f32f70fbbf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c77dede5e19d83a98 : Universal (edge c431a8a4948110619) 18 :=
  by_window ([c7906ec83350a1d6b, ce67f622c5220c1d4] : List (Rule (edge c431a8a4948110619))).get 18 9 0 (by decide) (by decide)

def c7434db2e29ab5559 : Rule (edge ce22a06ef48cb74f7) :=
  labelled_rule ce22a06ef48cb74f7 cd14a54dca98f2bca c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c81945bb9b8ebf515) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c39d1e38896ecc39f : Rule (edge c1b67a21005ab58bd) :=
  labelled_rule c1b67a21005ab58bd cc05a8a5909cf90cb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cc0cbc53877aa7592) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca8ecebd6da0fef51 : Rule (edge c53bbd57c0fe3a80e) :=
  labelled_rule c53bbd57c0fe3a80e c467cc0ae1f7d0733 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cb390930657dec304) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c314c92dd5491284e : Universal (edge c00657f1589c3a68e) 18 :=
  by_window ([c2c26648d8896bef3, c66e3b8d127d57221] : List (Rule (edge c00657f1589c3a68e))).get 18 9 0 (by decide) (by decide)

theorem c986439706fc6429c : Universal (edge cf2d9b1ab54d80666) 19 :=
  ScoreSeed.by_scores ([c80a89d254fc844d7, ce7cb14d8fba470e8] : List (Rule (edge cf2d9b1ab54d80666))).get 19 9 11 (by decide) c7796bc3fee9f5d19

theorem c7b6d87f6c1406f99 : Universal (edge c7668d0b29edbfcf1) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7668d0b29edbfcf1))).get ([caefb8004ab2cd4d5] : List (PortOrder.Rule (edge c7668d0b29edbfcf1))).get 24 12 (by decide) (by decide) (by decide)

theorem c6916607482f6f378 : Universal (edge c111cb4807f0e9d90) 26 := by
  intro V _ R law room; exact single c2a9b76b6dbbca433 R law (by change 26≤_; omega)

def c076d0d4899335ba3 : Rule (edge ca7709a376128da87) :=
  labelled_rule ca7709a376128da87 c4781a4657d72e7b6 cfec95f0682e5b52f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @ce1765bfac48fc5e1) (by decide) (by decide)

def c1b48a1da7ccc8cef : Rule (edge ce2c662283fe86cce) :=
  labelled_rule ce2c662283fe86cce c506505ea77394bb5 cfec95f0682e5b52f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ce1765bfac48fc5e1) (by decide) (by decide)

theorem c3eb87878fb177f65 : Universal (edge cc91f25151bd8b848) 14 :=
  LeafCertificates.relabel cc91f25151bd8b848 cc5676bbe70c05cb8 ([8, 4, 5, 6, 7, 0, 1, 2, 3, 9, 10, 11]).get true (by decide) (by decide) (by exact @c4de9d471bab77f2f) (by decide)

def c94a4e15d0a5a5bc7 : Rule (edge ca6f2650024c4d005) :=
  labelled_rule ca6f2650024c4d005 c333a878e83ea8d96 c2e9b0f73073f3733 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @ce726f11d1196edfe) (by decide) (by decide)

def c6a4c45416a14bdc7 : Rule (edge ca6f2650024c4d005) :=
  labelled_rule ca6f2650024c4d005 c4781a4657d72e7b6 cd6f8e7b506fd573d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @c21e210c7ea435f2c) (by decide) (by decide)

noncomputable def c292592b2e53ac92e : PortOrder.Rule (edge cadde8a105fbac48b) :=
  PortOrder.labelled cadde8a105fbac48b (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c7812a73a6bc36ec8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c7812a73a6bc36ec8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @c9d5e3e96f737c7cf) (by exact @c7227043c9b76d235))
    c9d92380f157850c3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadde8a105fbac48b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c7812a73a6bc36ec8 c506505ea77394bb5) p)) (c9d92380f157850c3 e.1) (c9d92380f157850c3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc8e6b8bc6f1de621 : Rule (edge c0755facb572804fa) :=
  labelled_rule c0755facb572804fa c23c160a343dda29e c2e9b0f73073f3733 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @ce726f11d1196edfe) (by decide) (by decide)

theorem c10d6aa71fd2a1a57 : Universal (edge cb10fc2815a0e59ae) 14 :=
  LeafCertificates.relabel cb10fc2815a0e59ae cf482401a42406b39 ([8, 4, 5, 6, 7, 0, 1, 2, 3, 9, 10, 11]).get true (by decide) (by decide) (by exact @c786ead8c52574a78) (by decide)

theorem s107r0t2 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c8da2f8f6c7a99e1a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb8090a8943ee95bc) (by decide)

theorem cafec81878d48b03a : Universal (edge c1c6e65b93209186f) 16 :=
  ScoreSeed.by_scores ([c627e3b529ac7a963, c113fb1bd4d91c10d] : List (Rule (edge c1c6e65b93209186f))).get 16 7 8 (by decide) (PortOrder.turn_middle (D:=edge c1c6e65b93209186f) (E:=edge ca75c793b699a40aa) (by decide) c63f320ae4b33890e (by decide))

theorem cc7f8d79f45461c73 : Universal (edge c5d6586286b81ae12) 16 :=
  combine_pieces c5d6586286b81ae12 c1a958d0a3ce75655 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c56b4d29459050a93) (by exact @c066a270a282d42d0) (by decide) (by decide)

noncomputable def c8dc5a0a48ff3a6ec : PortOrder.Rule (edge c65c8f318a33679f6) :=
  PortOrder.labelled c65c8f318a33679f6 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cd41527a14aefcaae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c65c8f318a33679f6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cd41527a14aefcaae c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4616786636dc0b86 : PortOrder.Rule (edge c0c95a66e5d3e1821) :=
  PortOrder.labelled c0c95a66e5d3e1821 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cd41527a14aefcaae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0c95a66e5d3e1821.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cd41527a14aefcaae c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdc3101f8cdea3087 : PortOrder.Rule (edge c4dfb66a099a66137) :=
  PortOrder.labelled c4dfb66a099a66137 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cd41527a14aefcaae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4dfb66a099a66137.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cd41527a14aefcaae c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4ff0ea22e05e75f5 : PortOrder.Rule (edge cca051a654d5b6232) :=
  PortOrder.labelled cca051a654d5b6232 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cd41527a14aefcaae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cca051a654d5b6232.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd41527a14aefcaae c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc745832fca5e626e : PortOrder.Rule (edge c2e4df2e4f801837e) :=
  PortOrder.labelled c2e4df2e4f801837e (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 14 0) (PortOrder.four 0 19 14 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cd41527a14aefcaae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e4df2e4f801837e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd41527a14aefcaae c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc6325fd7ba48397f : Rule (edge c009fc292f86cd94e) :=
  labelled_rule c009fc292f86cd94e cd072ee99b1d817c8 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @ccaff59ca54e55c7c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c20611f5e9ca88128 : Rule (edge c009fc292f86cd94e) :=
  labelled_rule c009fc292f86cd94e c506505ea77394bb5 c6dd76524eb32cb77 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cbb82155918de8dba) (by decide) (by decide)

def c174367516e618ccb : Rule (edge c99dc6abe2628af2e) :=
  labelled_rule c99dc6abe2628af2e c4781a4657d72e7b6 ce5b1305787ee279f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @cee6b006f3fba8dba) (by decide) (by decide)

def cd834ef16c1a51fbc : Rule (edge c70410c251e0f8a57) :=
  labelled_rule c70410c251e0f8a57 c506505ea77394bb5 cd2543bbdfa5dc7cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cb8bb85604f042c9f) (by decide) (by decide)

theorem c52cb644ea9b5235f : Universal (edge c83f49d3bde6940f5) 20 :=
  combine_pieces c83f49d3bde6940f5 ccc14f942540ae23b c9d231e36a0aa4edd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    10 14 (by exact @c31869f6022307aad) (by exact @c3a785d7b04137512) (by decide) (by decide)

def c34c04da9415a73b2 : Rule (edge cfaee3d3f50457cf6) :=
  labelled_rule cfaee3d3f50457cf6 c4781a4657d72e7b6 ca2924901daf15a0b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @ce326a121244483a0) (by decide) (by decide)

def c0b346d635fba3dc0 : Rule (edge ce0e39ea745f2583f) :=
  labelled_rule ce0e39ea745f2583f c4781a4657d72e7b6 c8e6964eaa2a3f802 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @ce762a737d33e968a) (by decide) (by decide)

def c5efb8d76faaed987 : Rule (edge ce0e39ea745f2583f) :=
  labelled_rule ce0e39ea745f2583f c506505ea77394bb5 c962090442a1428b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ced0be6c633a5c9e1) (by decide) (by decide)

theorem c9326ef7a713f3922 : Universal (edge c5e6cca69b8c2ee54) 19 :=
  by_window ([c59d2b09cd272f8c8, c93b6dac46f2f8092] : List (Rule (edge c5e6cca69b8c2ee54))).get 19 1 8 (by decide) (by decide)

theorem c1658baa469a39c15 : Universal (edge cd0847ae9390c13a9) 21 :=
  combine_pieces cd0847ae9390c13a9 c69d8d0d152c89ee5 cd41527a14aefcaae ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 14 (by exact @cc9f72d394a53c4be) (by exact @c459dc544f9be4e93) (by decide) (by decide)

theorem ccba69370d7abf5ae : Universal (edge c04b17266a9a00f29) 22 :=
  combine_pieces c04b17266a9a00f29 c014a5221047c15a2 cd41527a14aefcaae ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 14 (by exact @cc8b27ec988f3f5f0) (by exact @c459dc544f9be4e93) (by decide) (by decide)

theorem c46d9d45dbea50c32 : Universal (edge cf7d95880d2df124d) 23 :=
  combine_pieces cf7d95880d2df124d cc41115d31640a09c cd41527a14aefcaae ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 14 (by exact @c531d89ddfd732936) (by exact @c459dc544f9be4e93) (by decide) (by decide)

def cd69cfb9f64a89ff4 : Rule (edge ca666ebf84db14ac6) :=
  labelled_rule ca666ebf84db14ac6 c4781a4657d72e7b6 c13d9dd1d2ea25842 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @cf3802893383972f7) (by decide) (by decide)

theorem c673a7008a1995e50 : Universal (edge c1b2a4d35a592516b) 15 :=
  ScoreSeed.by_scores ([c48a9306a6f071228, ce3d735f84959c6d9, c5821d0247ed3b44c, c44b80aad1d560849] : List (Rule (edge c1b2a4d35a592516b))).get 15 4 7 (by decide) c88da623ba300254c

noncomputable def c48358937120705b8 : PortOrder.Rule (edge caf225fedcbaef428) :=
  PortOrder.labelled caf225fedcbaef428 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 14 0) (PortOrder.four 14 15 14 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caf225fedcbaef428.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5792db152aa2cbd9 : PortOrder.Rule (edge caf225fedcbaef428) :=
  PortOrder.labelled caf225fedcbaef428 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 14 0) (PortOrder.four 15 12 14 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caf225fedcbaef428.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf1606b2b52994907 : PortOrder.Rule (edge c64db1df0cb5db23a) :=
  PortOrder.labelled c64db1df0cb5db23a (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 14 0) (PortOrder.four 16 1 15 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64db1df0cb5db23a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c228698a057213803 : PortOrder.Rule (edge c64db1df0cb5db23a) :=
  PortOrder.labelled c64db1df0cb5db23a (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 14 0) (PortOrder.four 15 16 14 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64db1df0cb5db23a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cd41527a14aefcaae c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca60f09d6c6fbb627 : Universal (edge cc4729e743d2121b5) 18 :=
  by_window ([cb831927c29264d45, cd1dedf6f75a0bbbf] : List (Rule (edge cc4729e743d2121b5))).get 18 1 8 (by decide) (by decide)

def cddf131b458bd374d : Rule (edge cff61f673b54edcc8) :=
  labelled_rule cff61f673b54edcc8 cd0897a1a2733ca6b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cd125ba3c7c2cd24d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf0c76d2ca4b65c54 : Universal (edge c2815d47007215fe5) 22 :=
  combine_pieces c2815d47007215fe5 c7f27ef9b1f26ba5f cd41527a14aefcaae ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 14 (by exact @c5386fa7250073d7f) (by exact @c459dc544f9be4e93) (by decide) (by decide)

noncomputable def cba79576ea17400e1 : PortOrder.Rule (edge c7a446b2808bee893) :=
  PortOrder.labelled c7a446b2808bee893 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 14 16 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7a446b2808bee893.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c20a0e1eecd1fb900 : PortOrder.Rule (edge c7a446b2808bee893) :=
  PortOrder.labelled c7a446b2808bee893 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 16 13 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7a446b2808bee893.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cc0452b9e9fd5e9ad : Universal (edge c6afb3779b00651c4) 14 :=
  LeafCertificates.relabel c6afb3779b00651c4 c2ab916ff4d68a2fc ([2, 6, 5, 7, 8, 1, 0, 9, 10, 3, 4, 11]).get false (by decide) (by decide) (by exact @c467c238a9460fdca) (by decide)

theorem c721f08b33b38d4e3 : Universal (edge c9eeaf250954396d9) 16 :=
  LeafCertificates.relabel c9eeaf250954396d9 cabf5f69803cdc681 ([1, 0, 6, 2, 3, 4, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @ce73b509c098b9d31) (by decide)

theorem c4a61bf89e8967360 : Universal (edge ca6138f0617e3dd7c) 13 :=
  combine_pieces ca6138f0617e3dd7c cc4135d9009cb13bf ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @c392f4e6c11198586) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

noncomputable def c3a41200901ffcf34 : PortOrder.Rule (edge c3d0ab9b0c12052ea) :=
  PortOrder.labelled c3d0ab9b0c12052ea (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 17 2 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3d0ab9b0c12052ea.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c906eacd926582ae4 : PortOrder.Rule (edge c3d0ab9b0c12052ea) :=
  PortOrder.labelled c3d0ab9b0c12052ea (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 14 0) (PortOrder.four 15 17 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c459dc544f9be4e93) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3d0ab9b0c12052ea.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cd41527a14aefcaae c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cadc13cd8d464a6c0 : Rule (edge c087a02cf4afb4496) :=
  labelled_rule c087a02cf4afb4496 c9da144d689b15193 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ce6c64785ebf80004) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce2998664d3d6fa94 : Rule (edge ce9fe6a5d8fd1279f) :=
  labelled_rule ce9fe6a5d8fd1279f cecd6b81135304592 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c209c88f05815f3da) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c42ff453911590984 : PortOrder.Rule (edge c99cac6e26767ac8f) :=
  PortOrder.labelled c99cac6e26767ac8f (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c99cac6e26767ac8f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8f893ab7268cd41c : PortOrder.Rule (edge c94f58f0fd47d52f5) :=
  PortOrder.labelled c94f58f0fd47d52f5 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c94f58f0fd47d52f5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd3c5e75e574006b2 : PortOrder.Rule (edge c0ee42373da90c211) :=
  PortOrder.labelled c0ee42373da90c211 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0ee42373da90c211.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c964b5b292c148546 : PortOrder.Rule (edge c9e62fac294d61ae4) :=
  PortOrder.labelled c9e62fac294d61ae4 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e62fac294d61ae4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c56b35fb2418b8443 : PortOrder.Rule (edge c0ba24fdb75d38efd) :=
  PortOrder.labelled c0ba24fdb75d38efd (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0ba24fdb75d38efd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c50c87862552c3392 : PortOrder.Rule (edge c9ae020883373e0ac) :=
  PortOrder.labelled c9ae020883373e0ac (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ae020883373e0ac.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cac1ac53be1194626 : PortOrder.Rule (edge c45953c3e1b85ac78) :=
  PortOrder.labelled c45953c3e1b85ac78 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c45953c3e1b85ac78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c76f7f27e708ad2e8 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c227517e9ea3e8041 : PortOrder.Rule (edge c8699e381aa10263f) :=
  PortOrder.labelled c8699e381aa10263f (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8699e381aa10263f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c71b4e3dd9df5e030 : PortOrder.Rule (edge c002d60b1115d3a06) :=
  PortOrder.labelled c002d60b1115d3a06 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c9f4a8c681bcfc57a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c002d60b1115d3a06.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3952c0cd9a481301 c506505ea77394bb5) p)) (c9f4a8c681bcfc57a e.1) (c9f4a8c681bcfc57a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cabbd35a7a2e79435 : PortOrder.Rule (edge c002d60b1115d3a06) :=
  PortOrder.labelled c002d60b1115d3a06 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c0d5b11d6eaa1e993 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c002d60b1115d3a06.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c0d5b11d6eaa1e993 e.1) (c0d5b11d6eaa1e993 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cffb4aae9404ea685 : PortOrder.Rule (edge c56b1f2edccfb1d04) :=
  PortOrder.labelled c56b1f2edccfb1d04 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2e0e4a972997bf03 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2e0e4a972997bf03 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd6f95cd43afe2f5b) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56b1f2edccfb1d04.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2e0e4a972997bf03 c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbfd2d7fd00aadb08 : PortOrder.Rule (edge c56b1f2edccfb1d04) :=
  PortOrder.labelled c56b1f2edccfb1d04 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c24e05113e902bf58 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c56b1f2edccfb1d04.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c24e05113e902bf58 e.1) (c24e05113e902bf58 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c72f8f4a8d0391748 : PortOrder.Rule (edge c08785ec0955e7eee) :=
  PortOrder.labelled c08785ec0955e7eee (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca44de6d475621d4a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca44de6d475621d4a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c74de2b067a0a3991) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c08785ec0955e7eee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca44de6d475621d4a c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f18fe48ac0f0a2a : PortOrder.Rule (edge c08785ec0955e7eee) :=
  PortOrder.labelled c08785ec0955e7eee (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cb1d24c61c271ce9c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c08785ec0955e7eee.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cb1d24c61c271ce9c e.1) (cb1d24c61c271ce9c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca07fc17f7f2ff9e5 : PortOrder.Rule (edge cc240c2b2b6c03fc8) :=
  PortOrder.labelled cc240c2b2b6c03fc8 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c000598350822ff74 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c000598350822ff74 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb3d5ce2f414d2ce4) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc240c2b2b6c03fc8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c000598350822ff74 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4a6a8864711b7a95 : PortOrder.Rule (edge cc240c2b2b6c03fc8) :=
  PortOrder.labelled cc240c2b2b6c03fc8 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c09d7495d71f71e3d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc240c2b2b6c03fc8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c09d7495d71f71e3d e.1) (c09d7495d71f71e3d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c17c3944f23f96892 : PortOrder.Rule (edge c4f8d4a615130f054) :=
  PortOrder.labelled c4f8d4a615130f054 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf8e0a56c88f0fe80 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf8e0a56c88f0fe80 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5e66d0c5c79304f6) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f8d4a615130f054.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf8e0a56c88f0fe80 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c135676674d0c0847 : PortOrder.Rule (edge c4f8d4a615130f054) :=
  PortOrder.labelled c4f8d4a615130f054 (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c6160ab3860f0905d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f8d4a615130f054.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c6160ab3860f0905d e.1) (c6160ab3860f0905d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c86f858be086b2a0c : Universal (edge c40c44c13335fc8e3) 17 :=
  LeafCertificates.relabel c40c44c13335fc8e3 cdc8bd14edc7a64bd ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c951754a85ecd0112) (by decide)

noncomputable def ca69d75238d210e72 : PortOrder.Rule (edge cc528ee59d9f0f81c) :=
  PortOrder.labelled cc528ee59d9f0f81c (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c730eec7c4d476bc3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc528ee59d9f0f81c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c730eec7c4d476bc3 e.1) (c730eec7c4d476bc3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5850726382644c19 : PortOrder.Rule (edge c8436d031756ca05c) :=
  PortOrder.labelled c8436d031756ca05c (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cf3420d9fd247f8b3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8436d031756ca05c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cf3420d9fd247f8b3 e.1) (cf3420d9fd247f8b3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9bd9aa54fb8bbf28 : PortOrder.Rule (edge cd55ccfc31c7666bf) :=
  PortOrder.labelled cd55ccfc31c7666bf (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc0fcbc5d33ab762c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc0fcbc5d33ab762c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c86f35c7c2e058e75) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd55ccfc31c7666bf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc0fcbc5d33ab762c c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c274047b012ec9e55 : PortOrder.Rule (edge cd55ccfc31c7666bf) :=
  PortOrder.labelled cd55ccfc31c7666bf (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd55ccfc31c7666bf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdf3669fd55d1b2fe : PortOrder.Rule (edge c395b8369bd472670) :=
  PortOrder.labelled c395b8369bd472670 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce1e0c85e50d076c6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce1e0c85e50d076c6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb1d235dbe75e9bf6) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c395b8369bd472670.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce1e0c85e50d076c6 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cec83dcc3fa817d9c : PortOrder.Rule (edge c395b8369bd472670) :=
  PortOrder.labelled c395b8369bd472670 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c395b8369bd472670.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb91006f861a1fba8 : PortOrder.Rule (edge cc1709b1cd63556fc) :=
  PortOrder.labelled cc1709b1cd63556fc (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5f315c32584dcf70 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5f315c32584dcf70 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c30b24391cc6303b8) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc1709b1cd63556fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5f315c32584dcf70 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca067883ff33e5f56 : PortOrder.Rule (edge cc1709b1cd63556fc) :=
  PortOrder.labelled cc1709b1cd63556fc (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc1709b1cd63556fc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6c14b8eb0f5d8976 : PortOrder.Rule (edge c6db6545016401826) :=
  PortOrder.labelled c6db6545016401826 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5744d4e4301a2b5b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5744d4e4301a2b5b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf629c1c95e9de9df) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6db6545016401826.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5744d4e4301a2b5b c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0bc390f1e8bfd586 : PortOrder.Rule (edge c6db6545016401826) :=
  PortOrder.labelled c6db6545016401826 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6db6545016401826.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccad4486718988c55 : PortOrder.Rule (edge c64c9ce40724b0a50) :=
  PortOrder.labelled c64c9ce40724b0a50 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64c9ce40724b0a50.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c026e5fd77ce56769 : PortOrder.Rule (edge c16f162719eb3ad1d) :=
  PortOrder.labelled c16f162719eb3ad1d (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16f162719eb3ad1d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c27207f37af0f1168 : PortOrder.Rule (edge c4e0e66791c221734) :=
  PortOrder.labelled c4e0e66791c221734 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfc5b2974a38ef357 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cfc5b2974a38ef357 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c70d00c22acccba76) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4e0e66791c221734.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfc5b2974a38ef357 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c459ff2e7f6a64e63 : PortOrder.Rule (edge c4e0e66791c221734) :=
  PortOrder.labelled c4e0e66791c221734 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4e0e66791c221734.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb0bb8db23746920c : PortOrder.Rule (edge cc8ad2cc7a254e9ef) :=
  PortOrder.labelled cc8ad2cc7a254e9ef (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8ad2cc7a254e9ef.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6ae968a46fffdad9 : PortOrder.Rule (edge cc3d85b48f876ee39) :=
  PortOrder.labelled cc3d85b48f876ee39 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb421744788572e9b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb421744788572e9b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cea3aa77f0ec8e4fe) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3d85b48f876ee39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb421744788572e9b c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3d2482bd7bc2e07a : PortOrder.Rule (edge cc3d85b48f876ee39) :=
  PortOrder.labelled cc3d85b48f876ee39 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @cf3fcdb0e5d7fb989) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3d85b48f876ee39.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c76f7f27e708ad2e8 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc0a72311f054bf6a : Rule (edge c0021955d27fb4c84) :=
  labelled_rule c0021955d27fb4c84 c3952c0cd9a481301 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c14b35c27ce6ff7d6 : PortOrder.Rule (edge c20205acaf6c990e4) :=
  PortOrder.labelled c20205acaf6c990e4 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c20205acaf6c990e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc2b3a4e33870a69b : PortOrder.Rule (edge ca2702e54a22874d7) :=
  PortOrder.labelled ca2702e54a22874d7 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2702e54a22874d7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3952c0cd9a481301 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc65b92725517bd8e : PortOrder.Rule (edge c302fbea7c1c413bd) :=
  PortOrder.labelled c302fbea7c1c413bd (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c302fbea7c1c413bd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c3952c0cd9a481301 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfa0f343707398d15 : PortOrder.Rule (edge c6591025ce125da1c) :=
  PortOrder.labelled c6591025ce125da1c (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6591025ce125da1c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c3952c0cd9a481301 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2b9e3321374ac761 : PortOrder.Rule (edge cec1b20fddc03b9c1) :=
  PortOrder.labelled cec1b20fddc03b9c1 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cec1b20fddc03b9c1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c3952c0cd9a481301 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c9946185ef961bd66 : Universal (edge c75df992ec745a457) 17 :=
  LeafCertificates.relabel c75df992ec745a457 cbe62825f1a88a9b2 ([6, 5, 7, 8, 0, 13, 14, 1, 2, 3, 4, 9, 10, 11, 12, 15]).get false (by decide) (by decide) (by exact @c945b587d7939dc0a) (by decide)

theorem c40077e40ea44c928 : Universal (edge c1b5967109a7ad1fe) 18 :=
  LeafCertificates.relabel c1b5967109a7ad1fe cce23e06ab78e5a3c ([6, 5, 7, 8, 0, 13, 14, 1, 2, 3, 4, 9, 10, 11, 12, 15, 16]).get false (by decide) (by decide) (by exact @c9b488b6993484434) (by decide)

theorem cdd9d78bdb6c9b597 : Universal (edge cbcb7ee51f5e506fd) 19 :=
  LeafCertificates.relabel cbcb7ee51f5e506fd c2fdafbb5e313fc9a ([6, 5, 7, 8, 0, 13, 14, 1, 2, 3, 4, 9, 10, 11, 12, 15, 16, 17]).get false (by decide) (by decide) (by exact @cada3e6b53e8087f5) (by decide)

noncomputable def cf7e58d845454df5b : PortOrder.Rule (edge cabe88978e7b0acd4) :=
  PortOrder.labelled cabe88978e7b0acd4 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c297a483088eba1b4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c297a483088eba1b4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cfcff11f5d3cbd714) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cabe88978e7b0acd4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c297a483088eba1b4 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3b408e8d8b93f898 : PortOrder.Rule (edge cabe88978e7b0acd4) :=
  PortOrder.labelled cabe88978e7b0acd4 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    cae18eee7bfc50a90 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cabe88978e7b0acd4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (cae18eee7bfc50a90 e.1) (cae18eee7bfc50a90 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4ae9fd2d6de423f7 : PortOrder.Rule (edge cabe88978e7b0acd4) :=
  PortOrder.labelled cabe88978e7b0acd4 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    cae18eee7bfc50a90 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cabe88978e7b0acd4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (cae18eee7bfc50a90 e.1) (cae18eee7bfc50a90 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9c21d4aa28babae1 : PortOrder.Rule (edge cf42a83503839e6db) :=
  PortOrder.labelled cf42a83503839e6db (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cca38c52fa2781649 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cca38c52fa2781649 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca224e85d473b873e) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf42a83503839e6db.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cca38c52fa2781649 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccf8c9e4bd8590d1a : PortOrder.Rule (edge cf42a83503839e6db) :=
  PortOrder.labelled cf42a83503839e6db (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c9858c7e04781ee7e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf42a83503839e6db.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (c9858c7e04781ee7e e.1) (c9858c7e04781ee7e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c63b3d85731392b80 : PortOrder.Rule (edge cf42a83503839e6db) :=
  PortOrder.labelled cf42a83503839e6db (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c9858c7e04781ee7e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf42a83503839e6db.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (c9858c7e04781ee7e e.1) (c9858c7e04781ee7e e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbbaa4721fb5d775b : PortOrder.Rule (edge c559dd1da36ac13c9) :=
  PortOrder.labelled c559dd1da36ac13c9 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cf6bab37139fa4332 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cf6bab37139fa4332 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c07464af303936e6d) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c559dd1da36ac13c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cf6bab37139fa4332 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf2ed20f7fe2357e2 : PortOrder.Rule (edge c559dd1da36ac13c9) :=
  PortOrder.labelled c559dd1da36ac13c9 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c4c47ab5a1a24cb48 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c559dd1da36ac13c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (c4c47ab5a1a24cb48 e.1) (c4c47ab5a1a24cb48 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce4dee496bcc447e9 : PortOrder.Rule (edge c559dd1da36ac13c9) :=
  PortOrder.labelled c559dd1da36ac13c9 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c4c47ab5a1a24cb48 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c559dd1da36ac13c9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c3952c0cd9a481301 c506505ea77394bb5) p)) (c4c47ab5a1a24cb48 e.1) (c4c47ab5a1a24cb48 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c00ca426b11761e83 : PortOrder.Rule (edge c4142b01ac150c625) :=
  PortOrder.labelled c4142b01ac150c625 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4142b01ac150c625.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0d7d2d93a731b43d : PortOrder.Rule (edge c4142b01ac150c625) :=
  PortOrder.labelled c4142b01ac150c625 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cac3af522a233f785) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4142b01ac150c625.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c3952c0cd9a481301 c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c830cd72e306168b9 : Rule (edge ce28ea31201928f2f) :=
  labelled_rule ce28ea31201928f2f c2716cdbca191df1b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c941c55298243f2fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf1b00f9bb782f735 : Rule (edge cae3e1683a18cdc5e) :=
  labelled_rule cae3e1683a18cdc5e c21dec441e4c2c282 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cdccac545352b7f36) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c7b8b76addcd16abe : PortOrder.Rule (edge cf938062c51a7ef17) :=
  PortOrder.labelled cf938062c51a7ef17 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf938062c51a7ef17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c15f9900abcfc010d : PortOrder.Rule (edge cb82bec9dae1edb59) :=
  PortOrder.labelled cb82bec9dae1edb59 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb82bec9dae1edb59.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd8029e6ff36cdeca : PortOrder.Rule (edge c00c65e0261e2ef58) :=
  PortOrder.labelled c00c65e0261e2ef58 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c00c65e0261e2ef58.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cefeb1accc11caca2 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd0637172685fb2c9 : PortOrder.Rule (edge cd82d521435d21dcb) :=
  PortOrder.labelled cd82d521435d21dcb (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd82d521435d21dcb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cefeb1accc11caca2 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced158cb9fd95024f : PortOrder.Rule (edge c0d243a149c99502b) :=
  PortOrder.labelled c0d243a149c99502b (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0d243a149c99502b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cefeb1accc11caca2 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3ad293bb3d1c6a27 : PortOrder.Rule (edge cda5b97942b40c792) :=
  PortOrder.labelled cda5b97942b40c792 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cda5b97942b40c792.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cefeb1accc11caca2 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf9af7dd175b8d8c7 : PortOrder.Rule (edge c92ed2cf522ad4301) :=
  PortOrder.labelled c92ed2cf522ad4301 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c92ed2cf522ad4301.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cefeb1accc11caca2 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce88326bb276ad4fd : PortOrder.Rule (edge ce96243a0f2a7a978) :=
  PortOrder.labelled ce96243a0f2a7a978 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e cefeb1accc11caca2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce96243a0f2a7a978.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cefeb1accc11caca2 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfd6cbf558a235d05 : PortOrder.Rule (edge c41a1000158cb117f) :=
  PortOrder.labelled c41a1000158cb117f (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c9f4a8c681bcfc57a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41a1000158cb117f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf31dba4c561e748b c506505ea77394bb5) p)) (c9f4a8c681bcfc57a e.1) (c9f4a8c681bcfc57a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c80ae7a2c643af73c : PortOrder.Rule (edge c41a1000158cb117f) :=
  PortOrder.labelled c41a1000158cb117f (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c0d5b11d6eaa1e993 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41a1000158cb117f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (c0d5b11d6eaa1e993 e.1) (c0d5b11d6eaa1e993 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb05e64facbf1417e : PortOrder.Rule (edge ceaa92294f6ec9eb2) :=
  PortOrder.labelled ceaa92294f6ec9eb2 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9981b2becee478c5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9981b2becee478c5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0cf566ff91eb90e2) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceaa92294f6ec9eb2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9981b2becee478c5 c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cca351ff085c71509 : PortOrder.Rule (edge ceaa92294f6ec9eb2) :=
  PortOrder.labelled ceaa92294f6ec9eb2 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 12 0) (PortOrder.four 15 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c24e05113e902bf58 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceaa92294f6ec9eb2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (c24e05113e902bf58 e.1) (c24e05113e902bf58 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf82b0a2412b7b99f : PortOrder.Rule (edge c454bfccc3e1a2cd5) :=
  PortOrder.labelled c454bfccc3e1a2cd5 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c861802e444a54b9c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c861802e444a54b9c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c988e95a52e7aa4f4) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c454bfccc3e1a2cd5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c861802e444a54b9c c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc67b4d3c5a35017f : PortOrder.Rule (edge c454bfccc3e1a2cd5) :=
  PortOrder.labelled c454bfccc3e1a2cd5 (PortOrder.four 5 0 11 0) (PortOrder.four 5 0 12 0) (PortOrder.four 16 0 12 0)
    (PortOrder.forests c23c160a343dda29e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cb1d24c61c271ce9c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c454bfccc3e1a2cd5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (cb1d24c61c271ce9c e.1) (cb1d24c61c271ce9c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfa1a99afee7d2a92 : PortOrder.Rule (edge ca1dcc66d97d17094) :=
  PortOrder.labelled ca1dcc66d97d17094 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb6c12bdc0bfb653 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cbb6c12bdc0bfb653 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c407c881945c00713) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca1dcc66d97d17094.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cbb6c12bdc0bfb653 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc4586c550318d2f4 : PortOrder.Rule (edge ca1dcc66d97d17094) :=
  PortOrder.labelled ca1dcc66d97d17094 (PortOrder.four 6 0 11 0) (PortOrder.four 6 0 12 0) (PortOrder.four 17 0 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c09d7495d71f71e3d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca1dcc66d97d17094.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (c09d7495d71f71e3d e.1) (c09d7495d71f71e3d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c669cd5df3ee6d7db : PortOrder.Rule (edge ca60946e441ab857f) :=
  PortOrder.labelled ca60946e441ab857f (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfe884decde3fb089 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cfe884decde3fb089 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7e71ba7b18e0d4b0) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca60946e441ab857f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfe884decde3fb089 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4d1b2e0310562c82 : PortOrder.Rule (edge ca60946e441ab857f) :=
  PortOrder.labelled ca60946e441ab857f (PortOrder.four 7 0 11 0) (PortOrder.four 7 0 12 0) (PortOrder.four 18 0 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c6160ab3860f0905d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca60946e441ab857f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (c6160ab3860f0905d e.1) (c6160ab3860f0905d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8212f32f8e3d0732 : Universal (edge c4f71e03f30256f26) 17 :=
  LeafCertificates.relabel c4f71e03f30256f26 c8d835640c284842a ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @ce73ecae1f50d9be3) (by decide)

noncomputable def c6227bd74238f52e3 : PortOrder.Rule (edge cecc49bcb97c55969) :=
  PortOrder.labelled cecc49bcb97c55969 (PortOrder.four 8 0 11 0) (PortOrder.four 8 0 12 0) (PortOrder.four 19 0 12 0)
    (PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c0ac2352b3caf5ecb c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @ca55cf2462b51fe6b) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c730eec7c4d476bc3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cecc49bcb97c55969.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c0ac2352b3caf5ecb c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (c730eec7c4d476bc3 e.1) (c730eec7c4d476bc3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6f52d55de06ad127 : PortOrder.Rule (edge cbc367f938379b711) :=
  PortOrder.labelled cbc367f938379b711 (PortOrder.four 9 0 11 0) (PortOrder.four 9 0 12 0) (PortOrder.four 20 0 12 0)
    (PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c24ffee5d32aab04e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c60bb4394bdb7f8aa) (by exact @c7227043c9b76d235) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cf3420d9fd247f8b3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbc367f938379b711.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c24ffee5d32aab04e c506505ea77394bb5 cefeb1accc11caca2 c506505ea77394bb5) p)) (cf3420d9fd247f8b3 e.1) (cf3420d9fd247f8b3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c629a2e7254362739 : PortOrder.Rule (edge cb4b3078ae56c1c2d) :=
  PortOrder.labelled cb4b3078ae56c1c2d (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdfa9e3fe1d6cddcf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cdfa9e3fe1d6cddcf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ca9bdf9599ed1aa14) (by exact @c7227043c9b76d235))
    ce929acc579350469 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb4b3078ae56c1c2d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdfa9e3fe1d6cddcf c506505ea77394bb5) p)) (ce929acc579350469 e.1) (ce929acc579350469 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3e3280ce15c684e3 : PortOrder.Rule (edge cb4b3078ae56c1c2d) :=
  PortOrder.labelled cb4b3078ae56c1c2d (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb4b3078ae56c1c2d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc5bcc7ecdcc40604 : PortOrder.Rule (edge c7d7a0ddead0f4cb1) :=
  PortOrder.labelled c7d7a0ddead0f4cb1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdf1f0fadfcb33dec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cdf1f0fadfcb33dec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c8ffe0f70a1bd66ae) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7d7a0ddead0f4cb1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cdf1f0fadfcb33dec c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdf887a4d63519a5e : PortOrder.Rule (edge c7d7a0ddead0f4cb1) :=
  PortOrder.labelled c7d7a0ddead0f4cb1 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7d7a0ddead0f4cb1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd5259bf923bc1a3a : PortOrder.Rule (edge cd58f702047278011) :=
  PortOrder.labelled cd58f702047278011 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c17df21cf71e37b7e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c17df21cf71e37b7e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce6807c5187002a29) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd58f702047278011.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c17df21cf71e37b7e c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb85e58349962704 : PortOrder.Rule (edge cd58f702047278011) :=
  PortOrder.labelled cd58f702047278011 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c7982d730e78930e4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd58f702047278011.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) p)) (c7982d730e78930e4 e.1) (c7982d730e78930e4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca6e57c3e1bcdee10 : PortOrder.Rule (edge cb3dcbd5715825b66) :=
  PortOrder.labelled cb3dcbd5715825b66 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f3517d3cd794def c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7f3517d3cd794def c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6cc472bda0294767) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb3dcbd5715825b66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7f3517d3cd794def c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8331bccc6b4ecff5 : PortOrder.Rule (edge cb3dcbd5715825b66) :=
  PortOrder.labelled cb3dcbd5715825b66 (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cbafc1c8cf2d287ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb3dcbd5715825b66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) p)) (cbafc1c8cf2d287ad e.1) (cbafc1c8cf2d287ad e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca154607956f08356 : PortOrder.Rule (edge c2762b6f41fb53e79) :=
  PortOrder.labelled c2762b6f41fb53e79 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cc5a8ea077c283315 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2762b6f41fb53e79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 cefeb1accc11caca2 c506505ea77394bb5) p)) (cc5a8ea077c283315 e.1) (cc5a8ea077c283315 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c578b6459fe4cdf52 : PortOrder.Rule (edge c9ef2482f3e957ffb) :=
  PortOrder.labelled c9ef2482f3e957ffb (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfa3cb71e63173a88 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cfa3cb71e63173a88 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c762c01aaabc39b00) (by exact @c7227043c9b76d235))
    c6a0fe614e6492b18 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ef2482f3e957ffb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cfa3cb71e63173a88 c506505ea77394bb5) p)) (c6a0fe614e6492b18 e.1) (c6a0fe614e6492b18 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb22254f899cb36ef : PortOrder.Rule (edge c9ef2482f3e957ffb) :=
  PortOrder.labelled c9ef2482f3e957ffb (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ef2482f3e957ffb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cff34066619eb3c08 : PortOrder.Rule (edge cd94f5ff24ab63e79) :=
  PortOrder.labelled cd94f5ff24ab63e79 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cda6655a835a62956 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cda6655a835a62956 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c78c78e92a2f84763) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd94f5ff24ab63e79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cda6655a835a62956 c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2f9dc62ef41ba8c9 : PortOrder.Rule (edge cd94f5ff24ab63e79) :=
  PortOrder.labelled cd94f5ff24ab63e79 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    c115ddef34326cb06 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd94f5ff24ab63e79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) p)) (c115ddef34326cb06 e.1) (c115ddef34326cb06 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c58def00c0c1a5fd2 : PortOrder.Rule (edge c39a4a5434a810ec0) :=
  PortOrder.labelled c39a4a5434a810ec0 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c255af75f3bdf2eea c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c255af75f3bdf2eea c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c09adea141dd7f58d) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c39a4a5434a810ec0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c255af75f3bdf2eea c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9ff6bdd0e594d5c9 : PortOrder.Rule (edge c39a4a5434a810ec0) :=
  PortOrder.labelled c39a4a5434a810ec0 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cd1dde2890c994b9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c39a4a5434a810ec0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc cefeb1accc11caca2 c506505ea77394bb5) p)) (cd1dde2890c994b9d e.1) (cd1dde2890c994b9d e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbaf4e8e37321a7e7 : PortOrder.Rule (edge c3d7c243d0b4c2566) :=
  PortOrder.labelled c3d7c243d0b4c2566 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c62a981c63205387c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c62a981c63205387c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5e6b54aa74571dbc) (by exact @c7227043c9b76d235))
    cb021d7bb67552c46 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3d7c243d0b4c2566.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c62a981c63205387c c506505ea77394bb5) p)) (cb021d7bb67552c46 e.1) (cb021d7bb67552c46 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca64849c9715d3ade : PortOrder.Rule (edge c3d7c243d0b4c2566) :=
  PortOrder.labelled c3d7c243d0b4c2566 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c8343b5cfaa1984a3) (by exact @c7227043c9b76d235))
    cc57f6965f24fe076 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3d7c243d0b4c2566.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cefeb1accc11caca2 c506505ea77394bb5) p)) (cc57f6965f24fe076 e.1) (cc57f6965f24fe076 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cd8c9414401bd0ca6 : Rule (edge c7227072d43cd1b54) :=
  labelled_rule c7227072d43cd1b54 cf31dba4c561e748b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cbfd67bd91463809d : PortOrder.Rule (edge c9c780cecd53f4f52) :=
  PortOrder.labelled c9c780cecd53f4f52 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9c780cecd53f4f52.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c620ab0d48bf93307 : PortOrder.Rule (edge ce1dbdcb21049f1c7) :=
  PortOrder.labelled ce1dbdcb21049f1c7 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1dbdcb21049f1c7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cf31dba4c561e748b c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c47a86b44c4e71c99 : PortOrder.Rule (edge cfd4c571c90058bba) :=
  PortOrder.labelled cfd4c571c90058bba (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfd4c571c90058bba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cf31dba4c561e748b c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13845900fe077179 : PortOrder.Rule (edge ceea13ce4c63ef0d2) :=
  PortOrder.labelled ceea13ce4c63ef0d2 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceea13ce4c63ef0d2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cf31dba4c561e748b c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf57dbf60d5ed04eb : PortOrder.Rule (edge c4b9acc1d2896a308) :=
  PortOrder.labelled c4b9acc1d2896a308 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cf31dba4c561e748b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b9acc1d2896a308.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cf31dba4c561e748b c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c0476cbde0a0cce9d : Rule (edge c1f681984e603a59a) :=
  labelled_rule c1f681984e603a59a c333a878e83ea8d96 c3dfe50edbf9c4a89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @ccafd2d9d865900d9) (by decide) (by decide)

def c74c682fa7e80c5ce : Rule (edge cf98c584b900b70e7) :=
  labelled_rule cf98c584b900b70e7 c333a878e83ea8d96 c9cc955fbd41ceaf5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @ce1670aebeca749ba) (by decide) (by decide)

def c86a5765d15f6a739 : Rule (edge cf98c584b900b70e7) :=
  labelled_rule cf98c584b900b70e7 c1fbf6d32ad0cb882 c83ff3929a3dc0067 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cb9ea8b28f7e03af2) (by exact @c6b6d77a3a7fa65e5) (by decide) (by decide)

noncomputable def c4cafccb04f5076af : PortOrder.Rule (edge cd3eebc1e3aac427b) :=
  PortOrder.labelled cd3eebc1e3aac427b (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c9a163b99f3668b9e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c9a163b99f3668b9e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cc2b58b29c1cec15a) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3eebc1e3aac427b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c9a163b99f3668b9e c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c11098d275749d42c : PortOrder.Rule (edge cd3eebc1e3aac427b) :=
  PortOrder.labelled cd3eebc1e3aac427b (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    cae18eee7bfc50a90 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3eebc1e3aac427b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (cae18eee7bfc50a90 e.1) (cae18eee7bfc50a90 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca61ca9c5fcf5ec0e : PortOrder.Rule (edge cd3eebc1e3aac427b) :=
  PortOrder.labelled cd3eebc1e3aac427b (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    cae18eee7bfc50a90 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd3eebc1e3aac427b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (cae18eee7bfc50a90 e.1) (cae18eee7bfc50a90 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2e87f48cf4d24c70 : PortOrder.Rule (edge c71cb187d940cae8b) :=
  PortOrder.labelled c71cb187d940cae8b (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c566fbd0fecad6845 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c566fbd0fecad6845 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cce2eb63941899d23) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c71cb187d940cae8b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c566fbd0fecad6845 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c59c99e560b3be4c2 : PortOrder.Rule (edge c71cb187d940cae8b) :=
  PortOrder.labelled c71cb187d940cae8b (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c9858c7e04781ee7e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c71cb187d940cae8b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (c9858c7e04781ee7e e.1) (c9858c7e04781ee7e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cca419cb0066849d5 : PortOrder.Rule (edge c71cb187d940cae8b) :=
  PortOrder.labelled c71cb187d940cae8b (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c9858c7e04781ee7e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c71cb187d940cae8b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (c9858c7e04781ee7e e.1) (c9858c7e04781ee7e e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd6db1de6dd00c971 : PortOrder.Rule (edge c3c8c841f33b95701) :=
  PortOrder.labelled c3c8c841f33b95701 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c3aba3c9a29c9ccd8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c3aba3c9a29c9ccd8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cccb2a5e2c09c51d1) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c8c841f33b95701.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c3aba3c9a29c9ccd8 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf3f16ec7cba0d1ea : PortOrder.Rule (edge c3c8c841f33b95701) :=
  PortOrder.labelled c3c8c841f33b95701 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c4c47ab5a1a24cb48 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c8c841f33b95701.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (c4c47ab5a1a24cb48 e.1) (c4c47ab5a1a24cb48 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0b4ed9efcf53c771 : PortOrder.Rule (edge c3c8c841f33b95701) :=
  PortOrder.labelled c3c8c841f33b95701 (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c4c47ab5a1a24cb48 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3c8c841f33b95701.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 cf31dba4c561e748b c506505ea77394bb5) p)) (c4c47ab5a1a24cb48 e.1) (c4c47ab5a1a24cb48 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9c6b900194a2f6dd : PortOrder.Rule (edge c34c3a4e7a0ef2933) :=
  PortOrder.labelled c34c3a4e7a0ef2933 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c30faaa9a9c64c5f0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c30faaa9a9c64c5f0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @caf4c3d241c8e7d37) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c34c3a4e7a0ef2933.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c30faaa9a9c64c5f0 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c184217b7289ae1d4 : PortOrder.Rule (edge c34c3a4e7a0ef2933) :=
  PortOrder.labelled c34c3a4e7a0ef2933 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c34c3a4e7a0ef2933.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdbc86ef8d51adf37 : PortOrder.Rule (edge c34c3a4e7a0ef2933) :=
  PortOrder.labelled c34c3a4e7a0ef2933 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cad82acd41f6d8f1c) (by exact @c7227043c9b76d235))
    c6297f3e9519481fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c34c3a4e7a0ef2933.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cf31dba4c561e748b c506505ea77394bb5) p)) (c6297f3e9519481fb e.1) (c6297f3e9519481fb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c41b1573782f1c594 : Universal (edge c580575306a20aebe) 22 :=
  by_window ([c153331bdeb55a5a0] : List (Rule (edge c580575306a20aebe))).get 22 0 11 (by decide) (by decide)

def c3c56fd52fc88a409 : Rule (edge c6a350c3e5cfe87e2) :=
  labelled_rule c6a350c3e5cfe87e2 c2e0602121315e29a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c0c9dfce9473e498f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1484361f875ddb68 : Rule (edge c90d3c0c656595555) :=
  labelled_rule c90d3c0c656595555 cbede697897c125fd c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c72cc11abb536d21f) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cb7f6199755f984ce : PortOrder.Rule (edge c4518e2b6c00ca9eb) :=
  PortOrder.labelled c4518e2b6c00ca9eb (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4518e2b6c00ca9eb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c10af51076ad3f01b c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8f4bfdadea328eed : PortOrder.Rule (edge c293fb8429b6f386a) :=
  PortOrder.labelled c293fb8429b6f386a (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c293fb8429b6f386a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c10af51076ad3f01b c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7f0063872884bf30 : PortOrder.Rule (edge cc3cf2ba6198cd948) :=
  PortOrder.labelled cc3cf2ba6198cd948 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3cf2ba6198cd948.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c10af51076ad3f01b c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9762e9d36904e7d4 : PortOrder.Rule (edge c8fc027025e3ddebe) :=
  PortOrder.labelled c8fc027025e3ddebe (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8fc027025e3ddebe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c10af51076ad3f01b c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd36d4cb75392a380 : PortOrder.Rule (edge cdd6ab113fb6047b4) :=
  PortOrder.labelled cdd6ab113fb6047b4 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdd6ab113fb6047b4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c10af51076ad3f01b c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c22e5d055a4d51461 : PortOrder.Rule (edge ce1daafc04638c91e) :=
  PortOrder.labelled ce1daafc04638c91e (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce1daafc04638c91e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c10af51076ad3f01b c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb80d44433d790d61 : PortOrder.Rule (edge ca34e27330770ff79) :=
  PortOrder.labelled ca34e27330770ff79 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca34e27330770ff79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c10af51076ad3f01b c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cccbdcb2462b41dc9 : PortOrder.Rule (edge c08f5a3ce9f67f257) :=
  PortOrder.labelled c08f5a3ce9f67f257 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c10af51076ad3f01b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c08f5a3ce9f67f257.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c10af51076ad3f01b c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c335180989f4d44c3 : PortOrder.Rule (edge c1544a59d58b56272) :=
  PortOrder.labelled c1544a59d58b56272 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c85f9d5e004d18110 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c85f9d5e004d18110 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd35401d1b9415825) (by exact @c7227043c9b76d235))
    c9f4a8c681bcfc57a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1544a59d58b56272.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c85f9d5e004d18110 c506505ea77394bb5) p)) (c9f4a8c681bcfc57a e.1) (c9f4a8c681bcfc57a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cabf56ac4751abdba : PortOrder.Rule (edge c1544a59d58b56272) :=
  PortOrder.labelled c1544a59d58b56272 (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @c0d71ec7f83479850) (by exact @c7227043c9b76d235))
    c0d5b11d6eaa1e993 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1544a59d58b56272.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c10af51076ad3f01b c506505ea77394bb5) p)) (c0d5b11d6eaa1e993 e.1) (c0d5b11d6eaa1e993 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

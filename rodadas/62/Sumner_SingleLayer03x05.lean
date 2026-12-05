import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer02x10

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c094d8decb21b99bd : Universal (edge cb4604c26bdfb5b06) 18 :=
  LeafCertificates.relabel cb4604c26bdfb5b06 cb52c70a883d76772 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15]).get false (by decide) (by decide) (by exact @c746a9fbf62622fc0) (by decide)

theorem ce3ffe4f26608665b : Universal (edge cf39e366b6a3c89c7) 19 :=
  LeafCertificates.relabel cf39e366b6a3c89c7 c228d98e1019a8e25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c611fff379b163b8a) (by decide)

def c1c1d1559f1954197 : Rule (edge c12e318004844fdfa) :=
  labelled_rule c12e318004844fdfa cbaa76f6514bb8fc9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c37e3dff3202c75e2) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c1d81a706b76b66b0 : PortOrder.Rule (edge c50cbaffc0c293e07) :=
  PortOrder.labelled c50cbaffc0c293e07 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 17 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc65fd127375c45b2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc65fd127375c45b2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf11d2eee3133ba96) (by exact @c7227043c9b76d235))
    c174d232ae64f0a22 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c50cbaffc0c293e07.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc65fd127375c45b2 c506505ea77394bb5) p)) (c174d232ae64f0a22 e.1) (c174d232ae64f0a22 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c6de24e48894acb03 : Universal (edge cf280f32d619c491e) 19 :=
  LeafCertificates.relabel cf280f32d619c491e c355286d945053c4f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c4e34030e721e1101) (by decide)

def c6caf5c462ba90aaa : Rule (edge c534d01f90cab0c2d) :=
  labelled_rule c534d01f90cab0c2d c356460431b2ea74e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cfdebba332e6d802b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2f1a8fff36558699 : Universal (edge cd14a6ea4eedfba65) 20 :=
  LeafCertificates.relabel cd14a6ea4eedfba65 cc1a88284ed572e4f ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @cec9c7d8a1559eae7) (by decide)

theorem c3cb672639a1f7073 : Universal (edge ca8ae4f3a44362875) 19 :=
  LeafCertificates.relabel ca8ae4f3a44362875 cfa99e905ae8153f6 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c2ab3efc89abef4aa) (by decide)

def c8ce3087ec24256be : Rule (edge c6eb19e1189bfc3c5) :=
  labelled_rule c6eb19e1189bfc3c5 caf9be37b68468d69 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c6f8f2e6c02c38882) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c24e0a8b966fee9f4 : Universal (edge cd33a70e0913ca4d9) 20 :=
  LeafCertificates.relabel cd33a70e0913ca4d9 c0020c9155d60b216 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @cdb358c6b825e8c3a) (by decide)

theorem cb4d0725896476111 : Universal (edge c35061eaa1634d971) 11 :=
  LeafCertificates.relabel c35061eaa1634d971 c3755ddb3152122ab ([1, 0, 7, 6, 8, 9, 10, 3, 2, 4, 5]).get true (by decide) (by decide) (by exact @cc1f78b27f3b68457) (by decide)

def c8af061521596e7c3 : Rule (edge c2bace745ad1049ea) :=
  labelled_rule c2bace745ad1049ea c5db4ec8ebf4466b2 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c0a8945bfbdeabd10) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s106pruned (j e : ℕ) (small : 12+j<20) (enough : s106coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2bace745ad1049ea) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccfa5e1d2d4340ace (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cfa0f0036293781ca) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbecc61c0543bf7a8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c94f796985faf107b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c68de8a2bc568ac26 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cb227732ed970d5c2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc9e087452b7c739e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c55e51dd6b8d2c12a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9400684f23ed9a04 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c1494f621d4609925) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c529e594181ee676c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c1b932bcc8733de66) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfa7495b5a2bb0110 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c928408b3f9804844) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1d2f68c714e83421 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd4ab9edd73ed6640) (by omega)

theorem c4d82c39132980311 : Universal (edge c5a24a6b34c03e923) 17 :=
  LeafCertificates.relabel c5a24a6b34c03e923 cc635b0cd7116f252 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14]).get false (by decide) (by decide) (by exact @cb9df8149e72884e7) (by decide)

theorem cbddf4487db389078 : Universal (edge c04397e4efe1480f8) 16 :=
  by_window ([c05d76d22d664c239, cd351e2e728e9fbb3] : List (Rule (edge c04397e4efe1480f8))).get 16 0 8 (by decide) (by decide)

theorem c253624ff97912444 : Universal (edge c9c1bd67908043674) 18 :=
  LeafCertificates.relabel c9c1bd67908043674 ce14f99a2be0109c9 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15]).get false (by decide) (by decide) (by exact @cef5de32b219bca36) (by decide)

theorem cd1183e2cea3e731e : Universal (edge c46e3e44e5815d857) 13 :=
  LeafCertificates.relabel c46e3e44e5815d857 cc19ad976470ed717 ([5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10]).get true (by decide) (by decide) (by exact @cae0b225e563c4b23) (by decide)

theorem ce48e0bfc2367de28 : Universal (edge c0455642a088b5294) 19 :=
  LeafCertificates.relabel c0455642a088b5294 cd877465d9242c584 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c8563025c2a765bba) (by decide)

theorem c9de29472755d99e6 : Universal (edge c6545af6aee8d73c7) 14 :=
  LeafCertificates.relabel c6545af6aee8d73c7 c55ff07dc62120d31 ([5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10, 11]).get true (by decide) (by decide) (by exact @ce7480b3a1a65b55c) (by decide)

theorem c231e92021e62c561 : Universal (edge c90835d27d78ed98d) 20 :=
  LeafCertificates.relabel c90835d27d78ed98d cbedae3a802d54e8a ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @c4c7e1e6eac9f0b2a) (by decide)

theorem c6ce6e2d0dd1ea568 : Universal (edge c2a424721994cf4fd) 15 :=
  LeafCertificates.relabel c2a424721994cf4fd cb1e78dc5e521d4e9 ([5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10, 11, 12]).get true (by decide) (by decide) (by exact @c97c00fa072aac898) (by decide)

theorem ca9e4bb0be5ed968b : Universal (edge cd1c93f89e131125b) 13 :=
  LeafCertificates.relabel cd1c93f89e131125b c052d6f4e540d081b ([1, 2, 4, 5, 6, 0, 7, 8, 9, 10, 3]).get true (by decide) (by decide) (by exact @ce16744db55a06610) (by decide)

def c95d7723046cf87a8 : Rule (edge c3f9a7c5d5538be6b) :=
  labelled_rule c3f9a7c5d5538be6b c6a27f08c53af7109 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 3 (by exact @cd87f35df5413c4ea) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cac90d2f32f70fbbf : Universal (edge cd388ad6fadaa161a) 19 :=
  LeafCertificates.relabel cd388ad6fadaa161a cd1b830cbad242aab ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c86a7d59fee5e31f5) (by decide)

def c7906ec83350a1d6b : Rule (edge c431a8a4948110619) :=
  labelled_rule c431a8a4948110619 c6a27f08c53af7109 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    9 4 (by exact @cd87f35df5413c4ea) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ce67f622c5220c1d4 : Rule (edge c431a8a4948110619) :=
  labelled_rule c431a8a4948110619 ca4809ba03a94bd29 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c91aa251ac725bf56) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c81945bb9b8ebf515 : Universal (edge cd14a54dca98f2bca) 20 :=
  LeafCertificates.relabel cd14a54dca98f2bca c9663f3ed201ef7ce ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @c8e0428d447d95f95) (by decide)

def cabe3106498171bfb : Rule (edge c1b67a21005ab58bd) :=
  labelled_rule c1b67a21005ab58bd c6a27f08c53af7109 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    9 5 (by exact @cd87f35df5413c4ea) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cc0cbc53877aa7592 : Universal (edge cc05a8a5909cf90cb) 15 :=
  LeafCertificates.relabel cc05a8a5909cf90cb c40176e757bf1fa88 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @ce22935cc69b275d1) (by decide)

theorem cb390930657dec304 : Universal (edge c467cc0ae1f7d0733) 19 :=
  LeafCertificates.relabel c467cc0ae1f7d0733 c3e161ba37a322aa2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c5f4c030bbec6e65c) (by decide)

def c2c26648d8896bef3 : Rule (edge c00657f1589c3a68e) :=
  labelled_rule c00657f1589c3a68e c202bf123ca50b350 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 3 (by exact @c1f07dafbfb1790ea) (by exact @c23283b870e88006f) (by decide) (by decide)

def c66e3b8d127d57221 : Rule (edge c00657f1589c3a68e) :=
  labelled_rule c00657f1589c3a68e c557178a338120e58 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c79fca7d195f5c3ea) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3143f090d2404280 : Rule (edge cb6e597e953746753) :=
  labelled_rule cb6e597e953746753 c9aa9321d54bd9b06 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @ca6c91fb2343b6ade) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c80a89d254fc844d7 : Rule (edge cf2d9b1ab54d80666) :=
  labelled_rule cf2d9b1ab54d80666 c8a45564167338d46 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cc074615fa8c2bade) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def caefb8004ab2cd4d5 : PortOrder.Rule (edge c7668d0b29edbfcf1) :=
  PortOrder.labelled c7668d0b29edbfcf1 (PortOrder.four 0 8 3 0) (PortOrder.four 0 10 3 0) (PortOrder.four 0 10 11 0)
    (PortOrder.forests c506505ea77394bb5 c9ac99c6031e78e06 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c9ac99c6031e78e06 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3f2185480de078b3) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c4ee651aa559660ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7668d0b29edbfcf1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c9ac99c6031e78e06 c333a878e83ea8d96 c506505ea77394bb5) p)) (c4ee651aa559660ac e.1) (c4ee651aa559660ac e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c2a9b76b6dbbca433 : Rule (edge c111cb4807f0e9d90) :=
  labelled_rule c111cb4807f0e9d90 c09f9f82a6b706b31 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c809b8216855a1eec) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c47f8b81a5cbbeab0 : Universal (edge cc150f8609ae7d8a6) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc150f8609ae7d8a6))).get ([c570da7ccf99387e7] : List (PortOrder.Rule (edge cc150f8609ae7d8a6))).get 28 14 (by decide) (by decide) (by decide)

theorem cfcb0b5c964c2203e : Universal (edge c9e5e44fbfaab0ccc) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9e5e44fbfaab0ccc))).get ([ccd2d3b4f54ec7789] : List (PortOrder.Rule (edge c9e5e44fbfaab0ccc))).get 32 16 (by decide) (by decide) (by decide)

theorem c91d68921f612199f : Universal (edge c1478bb89d3d9812a) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1478bb89d3d9812a))).get ([c03a82f557cb6fa96] : List (PortOrder.Rule (edge c1478bb89d3d9812a))).get 34 17 (by decide) (by decide) (by decide)

theorem cb40662836495ae80 : Universal (edge cedb30dbd83d38352) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cedb30dbd83d38352))).get ([cd735464c3a1c5c9b] : List (PortOrder.Rule (edge cedb30dbd83d38352))).get 36 18 (by decide) (by decide) (by decide)

theorem cd9ae5cdf4e867ef9 : Universal (edge c2a86693c7fa52b54) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2a86693c7fa52b54))).get ([c289a0969b6022dac] : List (PortOrder.Rule (edge c2a86693c7fa52b54))).get 38 19 (by decide) (by decide) (by decide)

def cc05d2fde4647f3e9 : Rule (edge cf4277a98edca5bf3) :=
  labelled_rule cf4277a98edca5bf3 c4a0a02743b81296a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c7302be0188b3c268) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce1765bfac48fc5e1 : Universal (edge cfec95f0682e5b52f) 12 :=
  LeafCertificates.relabel cfec95f0682e5b52f cccbd120e27151e1b ([8, 0, 1, 2, 3, 4, 5, 6, 7, 9]).get false (by decide) (by decide) (by exact @ce5b78253f6eaa3f2) (by decide)

def c065b7c26e8b7533a : Rule (edge c5c31aea281139da5) :=
  labelled_rule c5c31aea281139da5 c20c2d703b1aadbc9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c4b38242aca8ad283) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c37eb826dd0b7bd0e : Rule (edge ca7497f5eabbd9dc4) :=
  labelled_rule ca7497f5eabbd9dc4 ca979a63ed3a762f6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c1c86b71d4d5f0f7a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c05d7b89c216cb165 : Rule (edge c30a055d82c887805) :=
  labelled_rule c30a055d82c887805 c2206a3a1626080a2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cac341a186f3483be) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce726f11d1196edfe : Universal (edge c2e9b0f73073f3733) 9 :=
  LeafCertificates.relabel c2e9b0f73073f3733 ca65fae623a737205 ([2, 1, 4, 5, 6, 7, 0, 3]).get false (by decide) (by decide) (by exact @ce68911e1060ea9bc) (by decide)

theorem c21e210c7ea435f2c : Universal (edge cd6f8e7b506fd573d) 12 :=
  LeafCertificates.relabel cd6f8e7b506fd573d cef1ba6dc66b9d0e9 ([5, 0, 7, 8, 9, 2, 1, 3, 4, 6]).get false (by decide) (by decide) (by exact @cc8246749a8c928bd) (by decide)

theorem c9d5e3e96f737c7cf : Universal (edge c7812a73a6bc36ec8) 14 :=
  LeafCertificates.relabel c7812a73a6bc36ec8 c09c8161f3d7852bd ([1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @ceeb761fe717f695e) (by decide)

def c20ee6a58c1d481f4 : Rule (edge c26fac26e238bb52f) :=
  labelled_rule c26fac26e238bb52f cbdcacd65ff04e42a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c4f1ac50fbc7d5dad) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb8090a8943ee95bc : Universal (edge c8da2f8f6c7a99e1a) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8da2f8f6c7a99e1a))).get ([cf1215ff8874b263e, c9a163f845d288d36, ccdfb6e239160e3a4] : List (PortOrder.Rule (edge c8da2f8f6c7a99e1a))).get 33 16 (by decide) (by decide) (by decide)

def cb200f5889c877146 : Rule (edge c158487cc9ef061db) :=
  labelled_rule c158487cc9ef061db cf4b86ac02045e7d2 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @ce211290e0f76a001) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c49005f75f1a3fb8f : Rule (edge c55ba77bde28755d0) :=
  labelled_rule c55ba77bde28755d0 c0342f7024cccf61d c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c075566502e614042) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c95bf6aec53f74c46 : Rule (edge c55ba77bde28755d0) :=
  labelled_rule c55ba77bde28755d0 c4781a4657d72e7b6 c611a26e4e9832102 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @ce807378b5e94b983) (by decide) (by decide)

def c113fb1bd4d91c10d : Rule (edge c1c6e65b93209186f) :=
  labelled_rule c1c6e65b93209186f c506505ea77394bb5 c0a760322bbd658a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c37b1774ce0a47b2d) (by decide) (by decide)

def ce1593087fb866370 : Rule (edge c5833cd34e58f882a) :=
  labelled_rule c5833cd34e58f882a c73299d2396a56332 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @caf55a1e6e89f6af3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c459dc544f9be4e93 : Universal (edge cd41527a14aefcaae) 14 :=
  LeafCertificates.relabel cd41527a14aefcaae c3ea16248a07e8794 ([1, 0, 8, 9, 10, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @cec5b66470580bc69) (by decide)

def cef5bb8a043aeaed1 : Rule (edge cb0d6459fdaad2512) :=
  labelled_rule cb0d6459fdaad2512 c841f69f73b35c582 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c281d81cfc30d2e6e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8eee1a75b92de047 : Rule (edge c58ae9fab723a4f9f) :=
  labelled_rule c58ae9fab723a4f9f c50ed22ffa8351598 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cda37a68c36a22fee) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccaff59ca54e55c7c : Universal (edge cd072ee99b1d817c8) 9 :=
  LeafCertificates.relabel cd072ee99b1d817c8 c202bf123ca50b350 ([0, 1, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c1f07dafbfb1790ea) (by decide)

theorem cbb82155918de8dba : Universal (edge c6dd76524eb32cb77) 11 :=
  by_window ([c791b135407cb34c2, c4ec76a27c106a51a] : List (Rule (edge c6dd76524eb32cb77))).get 11 1 5 (by decide) (by decide)

def c6b9ac7f1b7eb1cca : Rule (edge c9fd9da05ee007812) :=
  labelled_rule c9fd9da05ee007812 c0d6a81e2b5e7d320 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @c5a05421e5ab8cde1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1e6141876e72ea54 : Rule (edge c70410c251e0f8a57) :=
  labelled_rule c70410c251e0f8a57 c4781a4657d72e7b6 cffdf83348424a070 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @ca3659f7086009ce8) (by decide) (by decide)

theorem cb8bb85604f042c9f : Universal (edge cd2543bbdfa5dc7cf) 13 :=
  by_window ([ce40027d4d982cce6, cc5f04d914aeb7049] : List (Rule (edge cd2543bbdfa5dc7cf))).get 13 1 5 (by decide) (by decide)

theorem ce762a737d33e968a : Universal (edge c8e6964eaa2a3f802) 11 :=
  LeafCertificates.relabel c8e6964eaa2a3f802 cfdf9afd738369538 ([0, 7, 8, 9, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c4a75a99446309ffa) (by decide)

theorem ced0be6c633a5c9e1 : Universal (edge c962090442a1428b3) 15 :=
  by_window ([cd7caf8b729c2aff6, c00d2e7a43bf411b8] : List (Rule (edge c962090442a1428b3))).get 15 5 0 (by decide) (by decide)

def c59d2b09cd272f8c8 : Rule (edge c5e6cca69b8c2ee54) :=
  labelled_rule c5e6cca69b8c2ee54 c4781a4657d72e7b6 cfad7f7113ba0ecaf ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c674baba754172e9c) (by decide) (by decide)

def c19abe79a9e463992 : Rule (edge ca666ebf84db14ac6) :=
  labelled_rule ca666ebf84db14ac6 c3a41aea450541d23 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @cf695dbad5abb2131) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c48a9306a6f071228 : Rule (edge c1b2a4d35a592516b) :=
  labelled_rule c1b2a4d35a592516b c4781a4657d72e7b6 c8cc7e74c36be6aa1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @c847661a2d5e339e0) (by decide) (by decide)

def ce3d735f84959c6d9 : Rule (edge c1b2a4d35a592516b) :=
  labelled_rule c1b2a4d35a592516b cf28531532297707b c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @cfe84f35763ca2f1e) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c5b8934eef1f86440 : PortOrder.Rule (edge c64db1df0cb5db23a) :=
  PortOrder.labelled c64db1df0cb5db23a (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd cc126684fe5e4c211 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd cc126684fe5e4c211 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @cc34e2c696dfe2598) (by exact @c7227043c9b76d235))
    c9d92380f157850c3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c64db1df0cb5db23a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd cc126684fe5e4c211 c506505ea77394bb5) p)) (c9d92380f157850c3 e.1) (c9d92380f157850c3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c8c1ac70d34342309 : Rule (edge cbfc3f1bddae544a2) :=
  labelled_rule cbfc3f1bddae544a2 c4781a4657d72e7b6 ca50eb105bffc9532 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @cd0d35ab428e12666) (by decide) (by decide)

def cd1dedf6f75a0bbbf : Rule (edge cc4729e743d2121b5) :=
  labelled_rule cc4729e743d2121b5 c4781a4657d72e7b6 c1ab447ed4b41cec7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @cdbaed8a17e28283a) (by decide) (by decide)

theorem cd125ba3c7c2cd24d : Universal (edge cd0897a1a2733ca6b) 21 :=
  combine_pieces cd0897a1a2733ca6b ccc14f942540ae23b c2aaa251819cdd1ea ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inr 11]).get
    10 15 (by exact @c31869f6022307aad) (by exact @ca615501701b9580f) (by decide) (by decide)

noncomputable def c512ab89b779944b0 : PortOrder.Rule (edge c7a446b2808bee893) :=
  PortOrder.labelled c7a446b2808bee893 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c45df3f19d0af8799 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c45df3f19d0af8799 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @c362684badd92eca7) (by exact @c7227043c9b76d235))
    c9d92380f157850c3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7a446b2808bee893.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c45df3f19d0af8799 c506505ea77394bb5) p)) (c9d92380f157850c3 e.1) (c9d92380f157850c3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ce6c64785ebf80004 : Universal (edge c9da144d689b15193) 12 :=
  LeafCertificates.relabel c9da144d689b15193 c5b2427cc007e3941 ([0, 7, 6, 8, 9, 1, 10, 11, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c209c88f05815f3da : Universal (edge cecd6b81135304592) 13 :=
  LeafCertificates.relabel cecd6b81135304592 caa4a918809db4dc3 ([0, 7, 6, 8, 9, 1, 10, 11, 2, 3, 4, 5, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem cf3fcdb0e5d7fb989 : Universal (edge c76f7f27e708ad2e8) 12 :=
  LeafCertificates.relabel c76f7f27e708ad2e8 c78d47a8e9917fd50 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cac3af522a233f785 : Universal (edge c3952c0cd9a481301) 12 :=
  LeafCertificates.relabel c3952c0cd9a481301 c27f5d0888828a199 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem cd6f95cd43afe2f5b : Universal (edge c2e0e4a972997bf03) 13 :=
  LeafCertificates.relabel c2e0e4a972997bf03 cb05ad0c67a07c176 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @ce7cb31f3a37bc9d1) (by decide)

theorem c74de2b067a0a3991 : Universal (edge ca44de6d475621d4a) 14 :=
  LeafCertificates.relabel ca44de6d475621d4a c343530a9fa0d6937 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @c690dce94fdcf599e) (by decide)

theorem c5e66d0c5c79304f6 : Universal (edge cf8e0a56c88f0fe80) 16 :=
  LeafCertificates.relabel cf8e0a56c88f0fe80 c5d50a88e93b6b2cd ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c7d7dc2af7230a590) (by decide)

noncomputable def c8811a69ee692e33d : PortOrder.Rule (edge cc8ad2cc7a254e9ef) :=
  PortOrder.labelled cc8ad2cc7a254e9ef (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd2e55709167534e2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd2e55709167534e2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf449d1501a762e8f) (by exact @c7227043c9b76d235))
    c2905c84b073c8254 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc8ad2cc7a254e9ef.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd2e55709167534e2 c506505ea77394bb5) p)) (c2905c84b073c8254 e.1) (c2905c84b073c8254 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s110r0t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 0 0) 30 :=
  SingleCatalog.placed _ cd969ad7c89f13183 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cdf03d5b1e3a730a1) (by decide)

theorem cfcff11f5d3cbd714 : Universal (edge c297a483088eba1b4) 13 :=
  LeafCertificates.relabel c297a483088eba1b4 cc9918a81ea163407 ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

theorem ca224e85d473b873e : Universal (edge cca38c52fa2781649) 14 :=
  LeafCertificates.relabel cca38c52fa2781649 c31e4c9a5122f5eeb ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @ce2c3791a3666591a) (by decide)

theorem c07464af303936e6d : Universal (edge cf6bab37139fa4332) 15 :=
  LeafCertificates.relabel cf6bab37139fa4332 c99764c077985db3a ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c08ceb1db493ed678) (by decide)

noncomputable def cdb1ae4ac08b4a5f9 : PortOrder.Rule (edge c4142b01ac150c625) :=
  PortOrder.labelled c4142b01ac150c625 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c08b128abb7539481 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c08b128abb7539481 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ceaa3a8176fa260b8) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4142b01ac150c625.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c08b128abb7539481 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s111r0t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 0 0) 30 :=
  SingleCatalog.placed _ cd969ad7c89f13183 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cdf03d5b1e3a730a1) (by decide)

theorem c941c55298243f2fe : Universal (edge c2716cdbca191df1b) 12 :=
  LeafCertificates.relabel c2716cdbca191df1b c5b2427cc007e3941 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem cdccac545352b7f36 : Universal (edge c21dec441e4c2c282) 13 :=
  LeafCertificates.relabel c21dec441e4c2c282 caa4a918809db4dc3 ([12, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c8343b5cfaa1984a3 : Universal (edge cefeb1accc11caca2) 12 :=
  LeafCertificates.relabel cefeb1accc11caca2 c78d47a8e9917fd50 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cad82acd41f6d8f1c : Universal (edge cf31dba4c561e748b) 12 :=
  LeafCertificates.relabel cf31dba4c561e748b ce53dbd5099375142 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem c0cf566ff91eb90e2 : Universal (edge c9981b2becee478c5) 13 :=
  LeafCertificates.relabel c9981b2becee478c5 cc80884b839208b56 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @cd20593a2f49febab) (by decide)

theorem c7e71ba7b18e0d4b0 : Universal (edge cfe884decde3fb089) 16 :=
  LeafCertificates.relabel cfe884decde3fb089 c44b6896ff7a97ea0 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @caec16810081ec79d) (by decide)

def c5d64840a08ca735c : Rule (edge c7227072d43cd1b54) :=
  labelled_rule c7227072d43cd1b54 c506505ea77394bb5 cf00ea6c70dd47459 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cf774cedf07e327c8) (by decide) (by decide)

theorem s113r0t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 0 0) 30 :=
  SingleCatalog.placed _ cd13cf47032ea45a0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce20934ccfd414e01) (by decide)

theorem cc2b58b29c1cec15a : Universal (edge c9a163b99f3668b9e) 13 :=
  LeafCertificates.relabel c9a163b99f3668b9e ccc1eb71d24391c82 ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @c089949a5063fd581) (by decide)

theorem cce2eb63941899d23 : Universal (edge c566fbd0fecad6845) 14 :=
  LeafCertificates.relabel c566fbd0fecad6845 c60810a297eaa9d92 ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cf9be8ef999b106d5) (by decide)

theorem cccb2a5e2c09c51d1 : Universal (edge c3aba3c9a29c9ccd8) 15 :=
  LeafCertificates.relabel c3aba3c9a29c9ccd8 c9998848295fa9af8 ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c0865dcfedc9ab2e4) (by decide)

theorem caf4c3d241c8e7d37 : Universal (edge c30faaa9a9c64c5f0) 14 :=
  LeafCertificates.relabel c30faaa9a9c64c5f0 cc49a469a2f371ed5 ([0, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cbd66d3d5a88c299d) (by decide)

theorem s114r0t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 0 0) 30 :=
  SingleCatalog.placed _ cd13cf47032ea45a0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce20934ccfd414e01) (by decide)

def c153331bdeb55a5a0 : Rule (edge c580575306a20aebe) :=
  labelled_rule c580575306a20aebe c506505ea77394bb5 cf9ec29f99013da9b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c19c39374f5a4379c) (by decide) (by decide)

theorem c0c9dfce9473e498f : Universal (edge c2e0602121315e29a) 12 :=
  LeafCertificates.relabel c2e0602121315e29a cff45595defe678a4 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem c72cc11abb536d21f : Universal (edge cbede697897c125fd) 13 :=
  LeafCertificates.relabel cbede697897c125fd ca2d3676af074cf83 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9, 12]).get false (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem c0d71ec7f83479850 : Universal (edge c10af51076ad3f01b) 12 :=
  LeafCertificates.relabel c10af51076ad3f01b ce53dbd5099375142 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem cc66a07aa312bb564 : Universal (edge cd0fcb41088637ff3) 13 :=
  LeafCertificates.relabel cd0fcb41088637ff3 cf56545ed6ee87023 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @cfa4b2bf83dd9b1f0) (by decide)

theorem cfc1de5ac9a98d689 : Universal (edge c615f8cffd14d4311) 14 :=
  LeafCertificates.relabel c615f8cffd14d4311 c506bd7a6b0ced382 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @c06d93ce66a1f9c2c) (by decide)

theorem c35a70fc6e90e7e7d : Universal (edge c8c271b8b9b511b31) 15 :=
  LeafCertificates.relabel c8c271b8b9b511b31 c139d03ee0b4bca02 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c799235c1e2af230a) (by decide)

theorem cfcf5d919b1ba686c : Universal (edge c60f16c09d1611d57) 16 :=
  LeafCertificates.relabel c60f16c09d1611d57 cbfb9dc90a76091e0 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c6b85abaf7c865ac2) (by decide)

theorem caf6699550808451f : Universal (edge ccb217ba30662b970) 13 :=
  LeafCertificates.relabel ccb217ba30662b970 caa4a918809db4dc3 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem cbb4a20865b777754 : Universal (edge cbc38179e25402d06) 12 :=
  LeafCertificates.relabel cbc38179e25402d06 c5eae2b08ab6c43da ([0, 1, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

def cc80d56eb24d8ecfb : Rule (edge c088f474d997f596e) :=
  labelled_rule c088f474d997f596e cc09fcc0e46d48475 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c9be2934e1fdcf14b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbefdf46d868a5b19 : Rule (edge ce6afeaf96da2deb3) :=
  labelled_rule ce6afeaf96da2deb3 ccfd77760e8e7c808 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cc2d0f1d47ff5fbd4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7fc9f7e7707966f0 : Rule (edge c677ac3e389c03a6d) :=
  labelled_rule c677ac3e389c03a6d c6cbae03e36406caa c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c1b43e0708a8e791f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cac55b4847c7c6cd1 : Universal (edge cfb8cd8b730415421) 8 :=
  LeafCertificates.relabel cfb8cd8b730415421 c3165e793cc359389 ([0, 1, 3, 4, 5, 6, 2]).get true (by decide) (by decide) (by exact @c60b695e6a2a53ae8) (by decide)

def c4e3d9d2b4983d71e : Rule (edge c31841be84d2d363e) :=
  labelled_rule c31841be84d2d363e cbb7aa67129b7a745 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cb1816f3aa0e29a3f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c495edcb4ecbf739f : Rule (edge c63b97bf6e1889c1d) :=
  labelled_rule c63b97bf6e1889c1d c1d91ae1ad4820e3f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @caf11f643612c4631) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c985101b722a6678c : Rule (edge c9a9ab639e6a91a08) :=
  labelled_rule c9a9ab639e6a91a08 c72d82de0ad645cd1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cfa3c7cfd9ad6bbad) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c37ec90cc74a604a8 : Rule (edge c7674524bfe904b4f) :=
  labelled_rule c7674524bfe904b4f c506505ea77394bb5 c7f5197e8402f6229 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c3aa71041212efde5) (by decide) (by decide)

theorem cb569db07526f39bb : Universal (edge cd92cfbf3d07b107d) 12 :=
  LeafCertificates.relabel cd92cfbf3d07b107d c5eae2b08ab6c43da ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

theorem c79f0d930a2f2ebd6 : Universal (edge c6526bb5d1a420745) 13 :=
  LeafCertificates.relabel c6526bb5d1a420745 c62611521a2e03098 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9, 12]).get false (by decide) (by decide) (by exact @c6c1660ded6b9a9bf) (by decide)

theorem ce8d64bb9482d2a5b : Universal (edge ca2bbff8442a03cdf) 12 :=
  LeafCertificates.relabel ca2bbff8442a03cdf c27f5d0888828a199 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem ce6319cfd750f3264 : Universal (edge c349ebe0a336ff74e) 13 :=
  LeafCertificates.relabel c349ebe0a336ff74e c875f1e58602ed998 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @cd845e86cda0eaea9) (by decide)

theorem c6bfe2edac898a508 : Universal (edge c2e5b13fb9327fdb5) 14 :=
  LeafCertificates.relabel c2e5b13fb9327fdb5 cd6d05cbfb9e94ac4 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cb98698b572a81ff6) (by decide)

theorem c95b745a1b20be580 : Universal (edge c497fea7509cee4ff) 15 :=
  LeafCertificates.relabel c497fea7509cee4ff c12e082247e662f4b ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c6711c352c8efe93d) (by decide)

theorem c5eb72585cb5cb403 : Universal (edge c040fdedee3031a9c) 13 :=
  LeafCertificates.relabel c040fdedee3031a9c caa4a918809db4dc3 ([12, 7, 6, 8, 9, 1, 10, 11, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c4e5785bc834fa254 : Universal (edge c1be1ed217e57d861) 12 :=
  LeafCertificates.relabel c1be1ed217e57d861 cff45595defe678a4 ([0, 1, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

def cacbe65d6bc887ed6 : Rule (edge c57b7e2882df02eaf) :=
  labelled_rule c57b7e2882df02eaf c6d480efa11b3ecc6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cfe777cf09f498937) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfe076fd795c41ffa : Rule (edge cfc6df46976b11492) :=
  labelled_rule cfc6df46976b11492 cf4b195d59ef8615c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c36b2ff9f223baa03) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4073fadb16fc7ab2 : Rule (edge c60b8522e4c95e106) :=
  labelled_rule c60b8522e4c95e106 c2fe8bdd8220bd3fd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @cc7457b0337a7ea59) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c83023dc07fdcf949 : Rule (edge c7f63ee3511c0d05d) :=
  labelled_rule c7f63ee3511c0d05d c94b55885876a8d00 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cf079627dc1c6aa76) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2dff7459e0825df4 : Rule (edge cd9717465ff04a1d8) :=
  labelled_rule cd9717465ff04a1d8 c333a878e83ea8d96 ce9c5ed732fb7eea5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c288092a5c3a5b866) (by decide) (by decide)

theorem c7cfbafdc8c3f801a : Universal (edge c0020eff9af64ad37) 10 :=
  by_window ([ccb400a9094b38e01, cde88cdda4fd6f3ab] : List (Rule (edge c0020eff9af64ad37))).get 10 0 5 (by decide) (by decide)

def cc42ad6ad73556978 : Rule (edge c40165edaf0d0cdf8) :=
  labelled_rule c40165edaf0d0cdf8 c23c160a343dda29e ce9c5ed732fb7eea5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c288092a5c3a5b866) (by decide) (by decide)

theorem c0a1347a873d876ac : Universal (edge cb83af5eb2acc8c3d) 11 :=
  LeafCertificates.relabel cb83af5eb2acc8c3d c3ac4052be41c0a96 ([8, 0, 9, 1, 2, 3, 4, 7, 5, 6]).get true (by decide) (by decide) (by exact @c59aa28d45a0f063c) (by decide)

def cc7251e6d645271f7 : Rule (edge c31eb67eb996a70ae) :=
  labelled_rule c31eb67eb996a70ae ccc295c0907edb1f0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c17d45d55d15c7f51) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c43e2a3aa2d96cd17 : Rule (edge cc2fc9418d9a0c3ec) :=
  labelled_rule cc2fc9418d9a0c3ec c333a878e83ea8d96 c5cd0f6dacde413cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c71b9ead749a4ec47) (by decide) (by decide)

def c5a34b32cf61a1828 : Rule (edge cc85ec39431230950) :=
  labelled_rule cc85ec39431230950 c0bb3588c92e34cc6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cbc0a08adfdbb71f6) (by exact @c7227043c9b76d235) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

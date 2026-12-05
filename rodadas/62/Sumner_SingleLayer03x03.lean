import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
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

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c5e44961ea6a3544a : Universal (edge c1837c99865270442) 12 :=
  LeafCertificates.relabel c1837c99865270442 c6ab0015bd0a80c81 ([6, 2, 1, 3, 4, 5, 0, 7, 8, 9]).get false (by decide) (by decide) (by exact @c5fd3cbe875b839ce) (by decide)

theorem c2a4515b7feefebb4 : Universal (edge ca4a2eeb8c5efa850) 16 :=
  LeafCertificates.relabel ca4a2eeb8c5efa850 cc1476f686dd7b759 ([0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 10, 9]).get false (by decide) (by decide) (by exact @c75d96f28450e140f) (by decide)

def cdfd02cca534e45ea : Rule (edge cabb41a9a5cfefbea) :=
  labelled_rule cabb41a9a5cfefbea cea902f4cde8d0dfe c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c3fab1be671ec014b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd89958b7c9a9e5e1 : Universal (edge c4cf93a8dd7c6df2c) 14 :=
  LeafCertificates.relabel c4cf93a8dd7c6df2c c0bbc4b8a69525a36 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]).get false (by decide) (by decide) (by exact @c260f04a4708402f7) (by decide)

def ceb907fd1d1008096 : Rule (edge c5d2171ca759008bb) :=
  labelled_rule c5d2171ca759008bb c333a878e83ea8d96 cea80ed4ae483199a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2]).get
    3 11 (by exact @c23283b870e88006f) (by exact @caadab152a000a893) (by decide) (by decide)

def c502b9cc62d2bb998 : Rule (edge cb817cf09e77c2a8f) :=
  labelled_rule cb817cf09e77c2a8f c333a878e83ea8d96 cc79298e4328b3b10 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @c23283b870e88006f) (by exact @cf225ade3406f69c0) (by decide) (by decide)

def c3cc0d6052b0388a1 : Rule (edge c52e69f9f4d98023e) :=
  labelled_rule c52e69f9f4d98023e c333a878e83ea8d96 cf737d49f53fd0dbc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c0567256acef636e2) (by decide) (by decide)

theorem cfd281a1c969b2541 : Universal (edge c20f0100bc684f287) 12 :=
  by_window ([ced4ddf77ea2688fd, cb832ed7428c4ceab] : List (Rule (edge c20f0100bc684f287))).get 12 1 5 (by decide) (by decide)

theorem cd37f06cd609bf2e2 : Universal (edge c409d08d666f06461) 13 :=
  LeafCertificates.relabel c409d08d666f06461 c78fef8bea53a8bad ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]).get false (by decide) (by decide) (by exact @ce6571bbb16d35aa1) (by decide)

theorem c3079ad78793b5a17 : Universal (edge ca03248a2d15b313f) 16 :=
  LeafCertificates.relabel ca03248a2d15b313f cc1476f686dd7b759 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 10, 9, 11]).get false (by decide) (by decide) (by exact @c75d96f28450e140f) (by decide)

def cfd0d865f5f2791c6 : Rule (edge c4428835eb7f6d7ae) :=
  labelled_rule c4428835eb7f6d7ae c05693f6f4d8cdfbe c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c6fcd902d37153e85) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf8659496918ff225 : Rule (edge c4428835eb7f6d7ae) :=
  labelled_rule c4428835eb7f6d7ae c333a878e83ea8d96 c0c9871192e4ba092 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @c6b2eccb214522305) (by decide) (by decide)

def c344194cd174888d8 : Rule (edge c76d0eaa7bcadf9f6) :=
  labelled_rule c76d0eaa7bcadf9f6 c333a878e83ea8d96 c560d81cb2a900d06 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @caf1a0502c47e7c72) (by decide) (by decide)

theorem cd7ff44fb14d13de4 : Universal (edge c28f1f39cb43e432e) 19 :=
  combine_pieces c28f1f39cb43e432e c7517c4eb6b9365ab c78fef8bea53a8bad ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @ce6571bbb16d35aa1) (by decide) (by decide)

theorem c49a426a180af1ffc : Universal (edge cca3743b3f2c209eb) 11 :=
  LeafCertificates.relabel cca3743b3f2c209eb ced9016732b54980d ([0, 1, 2, 3, 4, 8, 7, 5, 6]).get false (by decide) (by decide) (by exact @c6b3d5ae4b80dd313) (by decide)

def cd694213fc865d49a : Rule (edge c33a35e3c4582faf6) :=
  labelled_rule c33a35e3c4582faf6 c6336907414c08f95 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cfebf9c5dc83bfeaa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbe7e6ca976c83844 : Rule (edge c62df69978d9a2812) :=
  labelled_rule c62df69978d9a2812 c4781a4657d72e7b6 c684460b28ce90a52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @cc0c4b8f16642d6ff) (by decide) (by decide)

noncomputable def c661bed10b7c026f2 : PortOrder.Rule (edge c2081be6c3342476f) :=
  PortOrder.labelled c2081be6c3342476f (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 14 16 14 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c9ea9b6d90dd46bc4) (by exact @c7227043c9b76d235))
    cb4d1f138cec52783 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2081be6c3342476f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5) p)) (cb4d1f138cec52783 e.1) (cb4d1f138cec52783 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cda4a60f7b52d2608 : PortOrder.Rule (edge c2081be6c3342476f) :=
  PortOrder.labelled c2081be6c3342476f (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 14 0) (PortOrder.four 16 13 14 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c9ea9b6d90dd46bc4) (by exact @c7227043c9b76d235))
    cb4d1f138cec52783 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2081be6c3342476f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c4f20d97e2446ac26 c506505ea77394bb5) p)) (cb4d1f138cec52783 e.1) (cb4d1f138cec52783 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c05f0c557f0d6bde2 : Rule (edge c9df8a8c6a7ac6fcf) :=
  labelled_rule c9df8a8c6a7ac6fcf cede459520b1857c4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c16142a49ce117951) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5df98fa85490ad70 : Rule (edge c9df8a8c6a7ac6fcf) :=
  labelled_rule c9df8a8c6a7ac6fcf c333a878e83ea8d96 c576a89f98bc71797 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @cadd04d3514d8ed01) (by decide) (by decide)

def caeb6ab12f82bf1ea : Rule (edge ca8247a09ef3a801e) :=
  labelled_rule ca8247a09ef3a801e c1266cf2e5c8a17ae c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c225a6d0f4799bb8a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf2700bd778c514dd : Rule (edge c4dc6f74d59841595) :=
  labelled_rule c4dc6f74d59841595 c8f47257a584ed41a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c80ae736ded0f9ff7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4970d275b4ebb5f8 : Rule (edge c4dc6f74d59841595) :=
  labelled_rule c4dc6f74d59841595 c333a878e83ea8d96 cb4bc91e001cfeb8e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @ce9595e664c98dbac) (by decide) (by decide)

def c3bec4960da5d3f8e : Rule (edge cdcf44ea277c4b13e) :=
  labelled_rule cdcf44ea277c4b13e cfc76597a9f02c73e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c979ff16ff13c2c3b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0c1131d00cdc204b : Rule (edge cb77767c03f3cefa3) :=
  labelled_rule cb77767c03f3cefa3 c333a878e83ea8d96 c6fb2d317f797b4e9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @ce254fc5a62802674) (by decide) (by decide)

theorem c556bda51c9268fc3 : Universal (edge ca637e4ebf1ace347) 13 :=
  by_window ([c16e28adfb34da5c4, cd14ac4c5cbbf5b92] : List (Rule (edge ca637e4ebf1ace347))).get 13 1 6 (by decide) (by decide)

def cac91194eae2424c1 : Rule (edge c0efbe2632441446c) :=
  labelled_rule c0efbe2632441446c c333a878e83ea8d96 c6e8308fb61695a06 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c080b043d28f046c6) (by decide) (by decide)

theorem c3728ca270fb53e05 : Universal (edge c4fa2a0c1e317517c) 11 :=
  ScoreSeed.by_scores ([cb1395a4ce85877f7, c362a0f8869bf0264] : List (Rule (edge c4fa2a0c1e317517c))).get 11 3 8 (by decide) (PortOrder.turn_middle (D:=edge c4fa2a0c1e317517c) (E:=edge c391a5b192929bbee) (by decide) ccf8c70eff5867616 (by decide))

def c111bd5fb6e7744ed : Rule (edge c7c32ddf77e61a2a8) :=
  labelled_rule c7c32ddf77e61a2a8 c7df4d6b4afaf023e c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    9 1 (by exact @c30a5bb27f10b233e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c504ee0e1eb96b756 : Rule (edge c7c32ddf77e61a2a8) :=
  labelled_rule c7c32ddf77e61a2a8 c273341a000c34091 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c8f6ddb3eafa67fea) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2df6a367248d609f : Universal (edge c3a18ce50715ee6a2) 12 :=
  LeafCertificates.relabel c3a18ce50715ee6a2 c88dde89fb244511c ([0, 1, 5, 6, 7, 8, 9, 10, 2, 3, 4]).get true (by decide) (by decide) (by exact @c524262581ee105db) (by decide)

def c3fff0f2d543f1b01 : Rule (edge cff12728bfa6cff1c) :=
  labelled_rule cff12728bfa6cff1c cec2802fecedeab8b c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cdc6eee0ee5b9ce1e) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c222dbfd042282720 : PortOrder.Rule (edge cd7eb62a104976b7b) :=
  PortOrder.labelled cd7eb62a104976b7b (PortOrder.four 0 3 10 1) (PortOrder.four 0 3 13 1) (PortOrder.four 0 13 13 14)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8f00ea5235177ab8 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c8f00ea5235177ab8 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c43c32278eebb2153) (by exact @cd06fbaed28e3fe49))
    c98d44ce0c779ae87 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd7eb62a104976b7b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8f00ea5235177ab8 c4781a4657d72e7b6) p)) (c98d44ce0c779ae87 e.1) (c98d44ce0c779ae87 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c95227c4c56f1d021 : Universal (edge c1d05a7990471ed73) 18 :=
  combine_pieces c1d05a7990471ed73 ce9a9fe1773e586bb c8f00ea5235177ab8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c43c32278eebb2153) (by decide) (by decide)

def cf3b27b8f7710da29 : Rule (edge c6ffa42808b5665d2) :=
  labelled_rule c6ffa42808b5665d2 c506505ea77394bb5 c12d64ad57e02a873 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @caa0dd653447ace87) (by decide) (by decide)

def cbb0b3e27a524985e : Rule (edge c6ffa42808b5665d2) :=
  labelled_rule c6ffa42808b5665d2 cc4363236ee334645 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c064c8d0516eb3683) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ce4e3214f07f3927b : PortOrder.Rule (edge ce493616a96b7eb99) :=
  PortOrder.labelled ce493616a96b7eb99 (PortOrder.four 0 4 10 1) (PortOrder.four 0 4 13 1) (PortOrder.four 0 15 13 11)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c8f00ea5235177ab8 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c8f00ea5235177ab8 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c43c32278eebb2153) (by exact @cd06fbaed28e3fe49))
    c68bbce8fb8bd65f9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce493616a96b7eb99.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c8f00ea5235177ab8 c4781a4657d72e7b6) p)) (c68bbce8fb8bd65f9 e.1) (c68bbce8fb8bd65f9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

def c850060657ae587d2 : Rule (edge cdb6889cc19284093) :=
  labelled_rule cdb6889cc19284093 c506505ea77394bb5 ceabb7c93d9fd95b7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cfe0fcbdec3939bab) (by decide) (by decide)

def cb67e4ac7558aab6b : Rule (edge cdb6889cc19284093) :=
  labelled_rule cdb6889cc19284093 cc2e121320a86076b c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @c35170d3edcb98111) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4e85ab5dd7dac3a7 : Universal (edge c13a9bfce9348d075) 16 :=
  ScoreSeed.by_scores ([ce3beccaafbb112b2, c8d130025a7838ce3, c0f69776439387c08] : List (Rule (edge c13a9bfce9348d075))).get 16 6 8 (by decide) c965b484d6bd3a7c8

noncomputable def c00249be061c5dd59 : PortOrder.Rule (edge caa5fd2dedb2c44a1) :=
  PortOrder.labelled caa5fd2dedb2c44a1 (PortOrder.four 0 5 10 1) (PortOrder.four 0 5 13 1) (PortOrder.four 0 16 13 11)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c8f00ea5235177ab8 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c8f00ea5235177ab8 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c43c32278eebb2153) (by exact @cd06fbaed28e3fe49))
    cf277745393c84e30 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caa5fd2dedb2c44a1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c8f00ea5235177ab8 c4781a4657d72e7b6) p)) (cf277745393c84e30 e.1) (cf277745393c84e30 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

def c1efccaf6c6e87100 : Rule (edge c8c52595e9c321288) :=
  labelled_rule c8c52595e9c321288 c506505ea77394bb5 c330447c2a64932bd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c652d2fba94c2d031) (by decide) (by decide)

def ccaee1baf2a9b05e3 : Rule (edge c8c52595e9c321288) :=
  labelled_rule c8c52595e9c321288 cf12453b022e42f08 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @cbd1134ab34ca7141) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c94d7c7ee4e020862 : Rule (edge c9ca27b31f24b380a) :=
  labelled_rule c9ca27b31f24b380a c506505ea77394bb5 cfb7868f2e03870eb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c8bb6d7237ed43eab) (by decide) (by decide)

noncomputable def c681f998117821d21 : PortOrder.Rule (edge cbb639d10830e1f25) :=
  PortOrder.labelled cbb639d10830e1f25 (PortOrder.four 0 6 10 1) (PortOrder.four 0 6 13 1) (PortOrder.four 0 17 13 11)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c8f00ea5235177ab8 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c8f00ea5235177ab8 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c43c32278eebb2153) (by exact @cd06fbaed28e3fe49))
    cc8e11ad72cbc6217 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbb639d10830e1f25.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c8f00ea5235177ab8 c4781a4657d72e7b6) p)) (cc8e11ad72cbc6217 e.1) (cc8e11ad72cbc6217 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

def c657f1d55a0a04c63 : Rule (edge c7935458bf4623cad) :=
  labelled_rule c7935458bf4623cad c506505ea77394bb5 c79af0e05aae174ea ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c2b3205541ce9ec13) (by decide) (by decide)

def ceb55f1c4e7cef7b2 : Rule (edge c7935458bf4623cad) :=
  labelled_rule c7935458bf4623cad c7fe7a689e8530146 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @c67d4bf097529a0d5) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c632e5e6331efba1a : Rule (edge c6ab0918bcdc96009) :=
  labelled_rule c6ab0918bcdc96009 c506505ea77394bb5 ce6e29ace65e3c509 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c830cbc806a2234f1) (by decide) (by decide)

noncomputable def cf1d1ccb8e3a0a221 : PortOrder.Rule (edge c01ec12643db05015) :=
  PortOrder.labelled c01ec12643db05015 (PortOrder.four 0 7 10 1) (PortOrder.four 0 7 13 1) (PortOrder.four 0 18 13 11)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c8f00ea5235177ab8 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c8f00ea5235177ab8 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c43c32278eebb2153) (by exact @cd06fbaed28e3fe49))
    c037ef3b86833a27d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c01ec12643db05015.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c8f00ea5235177ab8 c4781a4657d72e7b6) p)) (c037ef3b86833a27d e.1) (c037ef3b86833a27d e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8e92e409e387f7eb : Universal (edge c1d0ebae3420172ff) 13 :=
  LeafCertificates.relabel c1d0ebae3420172ff c8f00ea5235177ab8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c43c32278eebb2153) (by decide)

def ce7ce5c79a5c8dfee : Rule (edge c563b7ff8e4b5d719) :=
  labelled_rule c563b7ff8e4b5d719 c4781a4657d72e7b6 c0e9add3f3bfc9209 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @c38d02b4b0d5a3f61) (by decide) (by decide)

theorem c21064e39314a1019 : Universal (edge c5e1922fe6e3b0baa) 10 :=
  combine_pieces c5e1922fe6e3b0baa c78a53794de2c585e c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @c01191323c02956b9) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c16f3baa966ce97d5 : Universal (edge c357dc492df115dba) 12 :=
  LeafCertificates.relabel c357dc492df115dba c6ab0015bd0a80c81 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0]).get true (by decide) (by decide) (by exact @c5fd3cbe875b839ce) (by decide)

theorem c306654c8226ff441 : Universal (edge ca5855d8084026f7a) 11 :=
  by_window ([cac9ab630cc638442, c834c58a2bd49878e] : List (Rule (edge ca5855d8084026f7a))).get 11 1 3 (by decide) (by decide)

theorem ca8f0ebe044a501ee : Universal (edge cde4c871048ec9bac) 13 :=
  combine_pieces cde4c871048ec9bac c78a53794de2c585e c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @c01191323c02956b9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cce124aa1b21be4e5 : Rule (edge c228c78de7af7aa03) :=
  labelled_rule c228c78de7af7aa03 c506505ea77394bb5 c0794800c7de5c65a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c6d3fa0ca0624d1ba) (by decide) (by decide)

theorem c59218c862281ec8a : Universal (edge c689d567b4dc9f646) 13 :=
  LeafCertificates.relabel c689d567b4dc9f646 c033f7108dab239b7 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @cbf0e37adfb4fcdb2) (by decide)

theorem cf6da3651603489f0 : Universal (edge c3a569cde57179448) 13 :=
  by_window ([c819dc290f78ae9b5, c62b70214036ef2be] : List (Rule (edge c3a569cde57179448))).get 13 1 4 (by decide) (by decide)

def c165c01092ba78db3 : Rule (edge c72866877618bd2cf) :=
  labelled_rule c72866877618bd2cf ce56b078a532a2938 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c44d49a9ee5189101) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c39ca3cee2c7c6717 : Universal (edge cd2a3887364d45a03) 13 :=
  by_window ([c8f9fbd9e1129bf84, c324f7a74067fee52] : List (Rule (edge cd2a3887364d45a03))).get 13 1 5 (by decide) (by decide)

theorem c28cd861b947936f6 : Universal (edge cbcf4de6586a4c3b2) 14 :=
  LeafCertificates.relabel cbcf4de6586a4c3b2 c147edd36d910d09d ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11]).get true (by decide) (by decide) (by exact @c0310d4341233cfa2) (by decide)

def ce84f0057e259dd49 : Rule (edge c0b58e5c660970919) :=
  labelled_rule c0b58e5c660970919 c4781a4657d72e7b6 c9698703940da205e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c2ef39014bd39f543) (by decide) (by decide)

def c982c6fc2c8d8953f : Rule (edge c354c4f2ed14040e5) :=
  labelled_rule c354c4f2ed14040e5 c4781a4657d72e7b6 c42870833408bdc83 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @c5a1f0c9ca51188ba) (by decide) (by decide)

theorem c4d3b60abd46266c6 : Universal (edge c73676013fcb98ace) 15 :=
  LeafCertificates.relabel c73676013fcb98ace c4b6c4d990c2d1799 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11, 12]).get true (by decide) (by decide) (by exact @c5ff3b5ac48af2fea) (by decide)

theorem c0e533f827f976de9 : Universal (edge cbb97f09d6edaece1) 15 :=
  by_window ([c342b3c20f566339f, cc57994728b395938] : List (Rule (edge cbb97f09d6edaece1))).get 15 1 6 (by decide) (by decide)

theorem c60fb9e5b4e64f009 : Universal (edge c6a572021e30cbbe7) 14 :=
  LeafCertificates.relabel c6a572021e30cbbe7 c7dcc26943a5a1345 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @cf0e049f1d5cd0e6d) (by decide)

def c478926a8a774cca2 : Rule (edge c18463b402d3ecefa) :=
  labelled_rule c18463b402d3ecefa c506505ea77394bb5 cf1c3d6e7418b39b5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c69fc450b4dca04d4) (by decide) (by decide)

theorem c665ea2569d76a34f : Universal (edge cd94816d2f830146a) 13 :=
  LeafCertificates.relabel cd94816d2f830146a cdb9cc232a856da6e ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @cb43e51dcf9c85564) (by decide)

theorem cde951086e9e18577 : Universal (edge c810366508c4f665f) 11 :=
  LeafCertificates.relabel c810366508c4f665f c2d09ca67da35b9b7 ([1, 2, 3, 4, 5, 6, 7, 0]).get false (by decide) (by decide) (by exact @c89b372940d817b90) (by decide)

theorem ccfddcbdbe64f901d : Universal (edge c9bb1128c54dfa19a) 17 :=
  combine_pieces c9bb1128c54dfa19a ce7947ca6cbb01957 c60e4edcc13648bb8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @c6e65cb480d534c6c) (by exact @cf385ad3122e86b31) (by decide) (by decide)

theorem c4ce5c82afafcec73 : Universal (edge c337972b8296fe208) 12 :=
  by_window ([c6c0912778b136ca3, c79730dc671a2abee] : List (Rule (edge c337972b8296fe208))).get 12 1 3 (by decide) (by decide)

def c3866f934756fa3b7 : Rule (edge cf483a75a5d848bdf) :=
  labelled_rule cf483a75a5d848bdf ce0561e3d0040d816 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @ccd49a7451b139b11) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd8127ef0938a6b01 : Rule (edge cf483a75a5d848bdf) :=
  labelled_rule cf483a75a5d848bdf c66361c02a11ce899 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    12 3 (by exact @ccd90f5e99c03a3a5) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cb30ac84d3b8f23b8 : Universal (edge cd0ef46f26704eb32) 19 :=
  combine_pieces cd0ef46f26704eb32 ce7947ca6cbb01957 c3c0978c043da7e9b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 14 (by exact @c6e65cb480d534c6c) (by exact @cc9982a951f5e8f16) (by decide) (by decide)

theorem c5f80bd3699184636 : Universal (edge ce8e7674fbea84ef7) 13 :=
  by_window ([cf34ff5146eb7bd3b, c8f062597577df501] : List (Rule (edge ce8e7674fbea84ef7))).get 13 1 4 (by decide) (by decide)

theorem c472185c637cfb06f : Universal (edge c0d32075a013b2a50) 14 :=
  LeafCertificates.relabel c0d32075a013b2a50 ca1a571184679581a ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11]).get true (by decide) (by decide) (by exact @c84f1b17320c004e1) (by decide)

theorem ca18be81d390bfdcf : Universal (edge c628506a83976f350) 14 :=
  by_window ([cd53dee8c5ee1ec1e, c51547d3f36570005] : List (Rule (edge c628506a83976f350))).get 14 1 4 (by decide) (by decide)

def c48662ee9870b8a5d : Rule (edge cd613adc6254e9e3a) :=
  labelled_rule cd613adc6254e9e3a c66361c02a11ce899 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inr (.inl 3)]).get
    12 4 (by exact @ccd90f5e99c03a3a5) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c60783be67e22518a : Universal (edge c49cc43d9e41d3177) 15 :=
  LeafCertificates.relabel c49cc43d9e41d3177 c1aa0eeaf19b4a1e3 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11, 12]).get true (by decide) (by decide) (by exact @c0e6785cf748d18e9) (by decide)

def c8cd2007bb7e4039a : Rule (edge c04eb610216c07ba6) :=
  labelled_rule c04eb610216c07ba6 c4781a4657d72e7b6 cc86a81141566e049 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c9705cdaffb99ebbd) (by decide) (by decide)

theorem caef29b54ac70f498 : Universal (edge c4bdb2e1dd1a33394) 15 :=
  by_window ([c09d6963cfd1254e3, c98994b0832fa7c8f] : List (Rule (edge c4bdb2e1dd1a33394))).get 15 1 5 (by decide) (by decide)

def c82e1f2093dd0b313 : Rule (edge c04eb610216c07ba6) :=
  labelled_rule c04eb610216c07ba6 c66361c02a11ce899 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inr (.inl 3), .inr (.inl 4)]).get
    12 5 (by exact @ccd90f5e99c03a3a5) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem ce41bbb67b83e03e3 : Universal (edge cd5d6bc4de99ddce7) 16 :=
  by_window ([c64a625070cffe3f8, c86c3380ea4f762c6] : List (Rule (edge cd5d6bc4de99ddce7))).get 16 1 5 (by decide) (by decide)

theorem caef70114cdf5bbba : Universal (edge cbaf343c3412690fe) 13 :=
  LeafCertificates.relabel cbaf343c3412690fe c2049cd9cdca243ca ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c96b5e99e80e83109) (by decide)

def c077ed64a97fe0c25 : Rule (edge c527992879917028c) :=
  labelled_rule c527992879917028c c66361c02a11ce899 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    12 6 (by exact @ccd90f5e99c03a3a5) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem cdb443b5e08733cd8 : Universal (edge c1d0ec7644b4cdd4c) 13 :=
  ScoreSeed.by_scores ([c3f9d2285e13efe0e, ca2008bd12930826e, c18d18ac1cf6adf11] : List (Rule (edge c1d0ec7644b4cdd4c))).get 13 2 8 (by decide) cceec21d5e2b2d82a

theorem c94daa0e57053caa3 : Universal (edge c442f5e8b0f595cb5) 14 :=
  LeafCertificates.relabel c442f5e8b0f595cb5 ceca12a26d4aa77ea ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11]).get true (by decide) (by decide) (by exact @cdc5739d57b532ba4) (by decide)

def c319ec5c4b1b37526 : Rule (edge c21ad9d069112392c) :=
  labelled_rule c21ad9d069112392c cb5ba98022367039d c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8]).get
    11 3 (by exact @c0e5d426d7c85af23) (by exact @c23283b870e88006f) (by decide) (by decide)

def c32a1d4a1a973622b : Rule (edge c407fb4ae0a333c69) :=
  labelled_rule c407fb4ae0a333c69 c4781a4657d72e7b6 c2fc177d90da7c564 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @cd4cdfbc9472a50d8) (by decide) (by decide)

def cd672b5adcf60aadc : Rule (edge c407fb4ae0a333c69) :=
  labelled_rule c407fb4ae0a333c69 cca1f508967164f7c c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @c1222e231a23732e4) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem caec7cee6d15d332d : Universal (edge c845da41252aa8c32) 15 :=
  by_window ([c1a7bfe35a4ce3cff, cada03086e3230e85] : List (Rule (edge c845da41252aa8c32))).get 15 1 3 (by decide) (by decide)

theorem c79b4e82ab450b54d : Universal (edge c2106655c758c3425) 15 :=
  LeafCertificates.relabel c2106655c758c3425 cdd84dd692affdab1 ([5, 2, 1, 3, 4, 6, 7, 8, 9, 0, 10, 11, 12]).get true (by decide) (by decide) (by exact @c2ecb2d5c599800f0) (by decide)

def c9a458febacef8eb6 : Rule (edge ca6249a731e2d5ded) :=
  labelled_rule ca6249a731e2d5ded c4781a4657d72e7b6 c92107ef1cf38083f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c06b532f57be0067d) (by decide) (by decide)

def c7e6bd39acc3d1be1 : Rule (edge ca6249a731e2d5ded) :=
  labelled_rule ca6249a731e2d5ded cb5ba98022367039d c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inr (.inl 3)]).get
    11 4 (by exact @c0e5d426d7c85af23) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c321b4f11fdc16040 : Rule (edge cb0f24c45b51d27c9) :=
  labelled_rule cb0f24c45b51d27c9 c4781a4657d72e7b6 c30e303f5b20c1439 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @ce9519c934701dece) (by decide) (by decide)

def c68a1f5a448043335 : Rule (edge c26660f3368356356) :=
  labelled_rule c26660f3368356356 c4781a4657d72e7b6 cf5f3d4f2c814f56f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c57c48d9e60e66adc) (by decide) (by decide)

def c055e99cec69152a7 : Rule (edge c26660f3368356356) :=
  labelled_rule c26660f3368356356 cca1f508967164f7c c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inr (.inl 3)]).get
    12 4 (by exact @c1222e231a23732e4) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cb74688b5d58abe8f : Universal (edge c7597bc2a2f701aa0) 17 :=
  by_window ([c9a30cd1c37ddfabc, c0a6d5a68a68ce0f8] : List (Rule (edge c7597bc2a2f701aa0))).get 17 1 4 (by decide) (by decide)

theorem c95558773db18d0d2 : Universal (edge c1e6b1cc533f72a4e) 12 :=
  LeafCertificates.relabel c1e6b1cc533f72a4e c27f5d0888828a199 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem s54r0t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 0 0) 30 :=
  SingleCatalog.placed _ c0e106581d1ad2901 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce87f16aaa8d442b7) (by decide)

theorem s54r1t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 1 0) 32 :=
  SingleCatalog.placed _ c03f0c7f87d6baf0c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c403a984955459572) (by decide)

theorem s54r2t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 2 0) 34 :=
  SingleCatalog.placed _ c67bb58aca71f83ed (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cebf287ffd60c4895) (by decide)

theorem cb3d5ce2f414d2ce4 : Universal (edge c000598350822ff74) 15 :=
  LeafCertificates.relabel c000598350822ff74 c2cafa5c2707eb2bb ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @ce2468cc58c322171) (by decide)

theorem ccc5f1547896a7b32 : Universal (edge c531d5da782b8bd36) 14 :=
  LeafCertificates.relabel c531d5da782b8bd36 c12e16300403f7d51 ([5, 4, 6, 0, 1, 2, 3, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cf3482d901cfe5a4a) (by decide)

theorem s54r5t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 5 0) 40 :=
  SingleCatalog.placed _ ce734f5fa4dafb8fe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8974b551ba823031) (by decide)

theorem c86f35c7c2e058e75 : Universal (edge cc0fcbc5d33ab762c) 13 :=
  LeafCertificates.relabel cc0fcbc5d33ab762c cc9918a81ea163407 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

theorem cb1d235dbe75e9bf6 : Universal (edge ce1e0c85e50d076c6) 14 :=
  LeafCertificates.relabel ce1e0c85e50d076c6 c31e4c9a5122f5eeb ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @ce2c3791a3666591a) (by decide)

theorem c30b24391cc6303b8 : Universal (edge c5f315c32584dcf70) 15 :=
  LeafCertificates.relabel c5f315c32584dcf70 c99764c077985db3a ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c08ceb1db493ed678) (by decide)

theorem cf629c1c95e9de9df : Universal (edge c5744d4e4301a2b5b) 16 :=
  LeafCertificates.relabel c5744d4e4301a2b5b c72ef18244b40c45a ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cae2241eb437b4492) (by decide)

theorem c70d00c22acccba76 : Universal (edge cfc5b2974a38ef357) 15 :=
  LeafCertificates.relabel cfc5b2974a38ef357 cd357806a88ebc508 ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @cacf84c17cdf945f4) (by decide)

noncomputable def c4c205f23a5511bcf : PortOrder.Rule (edge ccc9b8d5a062b0bb7) :=
  PortOrder.labelled ccc9b8d5a062b0bb7 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd2e55709167534e2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cd2e55709167534e2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cf449d1501a762e8f) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccc9b8d5a062b0bb7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd2e55709167534e2 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cea3aa77f0ec8e4fe : Universal (edge cb421744788572e9b) 15 :=
  LeafCertificates.relabel cb421744788572e9b c2427908969e8320f ([2, 1, 3, 4, 0, 9, 10, 5, 11, 12, 13, 6, 7, 8]).get true (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

theorem c42b937ce2f4e68c8 : Universal (edge c70e251a014d3980c) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c70e251a014d3980c))).get ([c803e9b46e7d78564, cff515bdfe2f7b881] : List (PortOrder.Rule (edge c70e251a014d3980c))).get 22 11 (by decide) (by decide) (by decide)

theorem cdd777232c6dc7857 : Universal (edge cbb77788e85c0e478) 12 :=
  LeafCertificates.relabel cbb77788e85c0e478 ce53dbd5099375142 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem s55r0t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 0 0) 30 :=
  SingleCatalog.placed _ cc6c7b748e81f161b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cae090a59176a7ea8) (by decide)

theorem s55r1t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 1 0) 32 :=
  SingleCatalog.placed _ c40e4d6ab14d6160e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c5f169a34aecde141) (by decide)

theorem c988e95a52e7aa4f4 : Universal (edge c861802e444a54b9c) 14 :=
  LeafCertificates.relabel c861802e444a54b9c c67996fa3f11938e2 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cd3dd95aa256ca23e) (by decide)

theorem ccafd2d9d865900d9 : Universal (edge c3dfe50edbf9c4a89) 14 :=
  by_window ([c3e1abbc6d5c1aa2d, c50d6fcc653f31ca4] : List (Rule (edge c3dfe50edbf9c4a89))).get 14 5 0 (by decide) (by decide)

theorem c407c881945c00713 : Universal (edge cbb6c12bdc0bfb653) 15 :=
  LeafCertificates.relabel cbb6c12bdc0bfb653 c85b7e23e6b1ee20c ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c494aab20d17c5f9e) (by decide)

theorem ce1670aebeca749ba : Universal (edge c9cc955fbd41ceaf5) 16 :=
  by_window ([c43602bc370d19ded, c17dec29c4a9d9e26] : List (Rule (edge c9cc955fbd41ceaf5))).get 16 6 0 (by decide) (by decide)

theorem c4b10785a9513714d : Universal (edge ce32bf66885d3c521) 14 :=
  by_window ([c708d03f0359c0d75] : List (Rule (edge ce32bf66885d3c521))).get 14 0 7 (by decide) (by decide)

theorem c58de68ca82ffe410 : Universal (edge ccaba312b79c3903b) 14 :=
  LeafCertificates.relabel ccaba312b79c3903b c37c00a8e60092f28 ([5, 4, 6, 0, 1, 2, 3, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c2a0ca6e33100d007) (by decide)

theorem s55r5t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 5 0) 40 :=
  SingleCatalog.placed _ c26225b0940bf1df9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ced8e6ffbf3aeae1e) (by decide)

theorem ca9bdf9599ed1aa14 : Universal (edge cdfa9e3fe1d6cddcf) 13 :=
  LeafCertificates.relabel cdfa9e3fe1d6cddcf ccc1eb71d24391c82 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @c089949a5063fd581) (by decide)

theorem c8ffe0f70a1bd66ae : Universal (edge cdf1f0fadfcb33dec) 14 :=
  LeafCertificates.relabel cdf1f0fadfcb33dec c60810a297eaa9d92 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cf9be8ef999b106d5) (by decide)

theorem ce6807c5187002a29 : Universal (edge c17df21cf71e37b7e) 15 :=
  LeafCertificates.relabel c17df21cf71e37b7e c9998848295fa9af8 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c0865dcfedc9ab2e4) (by decide)

theorem c6cc472bda0294767 : Universal (edge c7f3517d3cd794def) 16 :=
  LeafCertificates.relabel c7f3517d3cd794def c5328d561eb473d86 ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c959c07bdb7751dc9) (by decide)

theorem c762c01aaabc39b00 : Universal (edge cfa3cb71e63173a88) 14 :=
  LeafCertificates.relabel cfa3cb71e63173a88 cc49a469a2f371ed5 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cbd66d3d5a88c299d) (by decide)

theorem c78c78e92a2f84763 : Universal (edge cda6655a835a62956) 15 :=
  LeafCertificates.relabel cda6655a835a62956 c13431cfcb89f9d74 ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c3d9dd5d49e08c3fc) (by decide)

theorem c09adea141dd7f58d : Universal (edge c255af75f3bdf2eea) 16 :=
  LeafCertificates.relabel c255af75f3bdf2eea c5824973d0664d3d8 ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c53d5390b4b5de280) (by decide)

theorem c5e6b54aa74571dbc : Universal (edge c62a981c63205387c) 15 :=
  LeafCertificates.relabel c62a981c63205387c cbb51183791921b3c ([2, 1, 3, 4, 0, 9, 10, 5, 11, 12, 13, 6, 7, 8]).get true (by decide) (by decide) (by exact @c621dab49bddb5cfe) (by decide)

theorem c67ca813caba3f1ed : Universal (edge c47ae0e481ce0ee65) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c47ae0e481ce0ee65))).get ([ce138b4e830c305c5] : List (PortOrder.Rule (edge c47ae0e481ce0ee65))).get 22 11 (by decide) (by decide) (by decide)

theorem c6f1952f700e19508 : Universal (edge c39bb80ec26b6b537) 12 :=
  LeafCertificates.relabel c39bb80ec26b6b537 c5b2427cc007e3941 ([0, 7, 6, 8, 9, 3, 2, 4, 5, 1, 10, 11]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c983f978dcf601387 : Universal (edge c1892f0eb9901b556) 13 :=
  LeafCertificates.relabel c1892f0eb9901b556 caa4a918809db4dc3 ([0, 7, 6, 8, 9, 3, 2, 4, 5, 1, 10, 11, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c719cff2efa3da211 : Universal (edge cab6ece87d3fa4ad7) 12 :=
  LeafCertificates.relabel cab6ece87d3fa4ad7 c78d47a8e9917fd50 ([6, 5, 7, 8, 2, 1, 3, 4, 0, 9, 10]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cd35401d1b9415825 : Universal (edge c85f9d5e004d18110) 12 :=
  LeafCertificates.relabel c85f9d5e004d18110 c78d47a8e9917fd50 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cc9254940b3c57bc7 : Universal (edge ce2656a20148c8082) 14 :=
  ScoreSeed.by_scores ([cbaf242e6af67b8fb, cafc949b68f672332] : List (Rule (edge ce2656a20148c8082))).get 14 6 7 (by decide) (PortOrder.turn_middle (D:=edge ce2656a20148c8082) (E:=edge c4c6f6714dff42e33) (by decide) c4bde3b48694b947e (by decide))

theorem cecc96baecb207d85 : Universal (edge c67b5206dbb3d89c8) 16 :=
  by_window ([cf2e0148dcea75995, cd71c27427cac9350, c7d5d88816b7116c4] : List (Rule (edge c67b5206dbb3d89c8))).get 16 0 7 (by decide) (by decide)

theorem c487c93e484ba17fc : Universal (edge c781525f525e11f87) 19 :=
  by_window ([c0978a40963960207, cdbc61a85f626a31c, c4cdde35ec5452bdb] : List (Rule (edge c781525f525e11f87))).get 19 0 7 (by decide) (by decide)

theorem cc7eadce3f266c159 : Universal (edge c3a927a66878171af) 14 :=
  LeafCertificates.relabel c3a927a66878171af c10878cb4510280e4 ([5, 4, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cfdb066925aec5370) (by decide)

theorem cacffcf1c4c19adf4 : Universal (edge c52fee4e726a590b2) 19 :=
  combine_pieces c52fee4e726a590b2 cc41115d31640a09c ce36f3379ca5c856e ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @c531d89ddfd732936) (by exact @cacd6b21724f7f390) (by decide) (by decide)

theorem cf0f7e451842e39e5 : Universal (edge c68b88b362e73e075) 13 :=
  LeafCertificates.relabel c68b88b362e73e075 c3fbf778d0786516b ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @ccdb0585be39a4033) (by decide)

theorem c2dff957ca4e5cc52 : Universal (edge c25d17d3b95fead47) 14 :=
  LeafCertificates.relabel c25d17d3b95fead47 c7e8b5f5cbbb3148d ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cc2f186eb0857f0dc) (by decide)

theorem c6ad33773486868fe : Universal (edge c7c8092fc65fd56bd) 15 :=
  LeafCertificates.relabel c7c8092fc65fd56bd cf2b4fe7c17995d1b ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @cb54159f35f6695aa) (by decide)

theorem cc149bd0a4625091f : Universal (edge c18f538208361c24e) 16 :=
  LeafCertificates.relabel c18f538208361c24e c00e124c23d3aefd5 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c05fe8e95d4cba7b2) (by decide)

theorem ccd713d0b498eb196 : Universal (edge c67ae016b8362fdfa) 14 :=
  LeafCertificates.relabel c67ae016b8362fdfa c66bc1ddcd9559a2e ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cb58abc78f39d7ae5) (by decide)

theorem ca82c3e77fb9eed13 : Universal (edge c63d383d851e78de5) 15 :=
  LeafCertificates.relabel c63d383d851e78de5 c0e21b24fc48c7e65 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c26db5f3ed9c1dfc7) (by decide)

theorem c6834b2248cfef463 : Universal (edge c58a31bb3e2a236ad) 16 :=
  LeafCertificates.relabel c58a31bb3e2a236ad cbb02f718d7f1809b ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cc7087287e2ebc48c) (by decide)

theorem c883ebbff2f93e498 : Universal (edge c5613b63824f1a455) 15 :=
  LeafCertificates.relabel c5613b63824f1a455 cbb51183791921b3c ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c621dab49bddb5cfe) (by decide)

def c2aa6efe008ceb6f0 : Rule (edge c394433831b5035d4) :=
  labelled_rule c394433831b5035d4 c506505ea77394bb5 c2f47caf7cc521968 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c7510264fea5dbd70) (by decide) (by decide)

theorem c15def8be5b36b7ca : Universal (edge c1ab4df2ad86058b5) 12 :=
  LeafCertificates.relabel c1ab4df2ad86058b5 c5b2427cc007e3941 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c2ad95476b47dc886 : Universal (edge c7a0c2f0938965eb4) 13 :=
  LeafCertificates.relabel c7a0c2f0938965eb4 caa4a918809db4dc3 ([12, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c661d32e53e1d7ec7 : Universal (edge c72fb0f4b1a8d78a1) 12 :=
  LeafCertificates.relabel c72fb0f4b1a8d78a1 c78d47a8e9917fd50 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cfd0f43f3f459d5d9 : Universal (edge cb1884a8b8796f166) 12 :=
  LeafCertificates.relabel cb1884a8b8796f166 c78d47a8e9917fd50 ([6, 5, 7, 8, 0, 9, 10, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c9318bd7c00bb9b37 : Universal (edge c2db9dc466ab704c7) 12 :=
  by_window ([c2fcfbb17315403f3, cebd2e296cad348ea, cd0922e0f61f286ea] : List (Rule (edge c2db9dc466ab704c7))).get 12 0 5 (by decide) (by decide)

def cf970344be96aa422 : Rule (edge ccb5f53556ab892c4) :=
  labelled_rule ccb5f53556ab892c4 c3d4be891226ccf38 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @ce35171bf7fa4305d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf79a183565de6388 : Rule (edge cc8ae086107014b1b) :=
  labelled_rule cc8ae086107014b1b c94b62a47af393b45 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c62ab3f0fdf8302f9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0f7cb5665d252a6c : Rule (edge cfabf28dfd73f17ab) :=
  labelled_rule cfabf28dfd73f17ab ccf0cfb2b689c2132 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c6270755c521e48b8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca1ba7386ee95a2b2 : Universal (edge cdf98263e0f8de330) 13 :=
  LeafCertificates.relabel cdf98263e0f8de330 c4ad0abe317c70f7b ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @cb749a47362d6dd38) (by decide)

theorem c60e198e3a2af4c4b : Universal (edge c39621f2ed5db9c21) 14 :=
  LeafCertificates.relabel c39621f2ed5db9c21 c3e6487ef4db59851 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cf5ead38d9358485f) (by decide)

theorem c988a820b28370c0b : Universal (edge cf94927138d0ab6f7) 15 :=
  LeafCertificates.relabel cf94927138d0ab6f7 c8932e7373d7e02fc ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c1b4b7de897a987d4) (by decide)

theorem c1369335160cb032c : Universal (edge c88ccfe635dff1ff0) 16 :=
  LeafCertificates.relabel c88ccfe635dff1ff0 cc9f46d9c48448070 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c0c45c1b467b1b87e) (by decide)

theorem c627084acbfd08499 : Universal (edge c826086b7b7b879b9) 14 :=
  LeafCertificates.relabel c826086b7b7b879b9 ceeed238d9d1b0881 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @c8ea35e0a7df8af21) (by decide)

theorem c4d8a386316ec7299 : Universal (edge ce7a7660ed55d0ca6) 15 :=
  LeafCertificates.relabel ce7a7660ed55d0ca6 cceedb13ec03da896 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c63d8278837271dfa) (by decide)

theorem cb93bf17e07beb9b4 : Universal (edge cbef47f4c67602fa0) 16 :=
  LeafCertificates.relabel cbef47f4c67602fa0 c40f69b94a6c6a7ae ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cbc8504fcaa836f39) (by decide)

theorem c62541be5fedb1ed8 : Universal (edge caee495d410028190) 15 :=
  LeafCertificates.relabel caee495d410028190 c2427908969e8320f ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

def c5b517ad3c86c2ec5 : Rule (edge cdb3800160aabe5bc) :=
  labelled_rule cdb3800160aabe5bc c506505ea77394bb5 c851ea67f6066d784 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c8516f48ec7bd556e) (by decide) (by decide)

theorem ce97ed6a9955f733d : Universal (edge c2a4b23abfd932f19) 12 :=
  LeafCertificates.relabel c2a4b23abfd932f19 cff45595defe678a4 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11]).get false (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem cd535de38bdc871fe : Universal (edge c00b13750dafa08a2) 13 :=
  LeafCertificates.relabel c00b13750dafa08a2 ca2d3676af074cf83 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11, 12]).get false (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem c6b60499cf53b6755 : Universal (edge c92de62ddd425248b) 12 :=
  LeafCertificates.relabel c92de62ddd425248b ce53dbd5099375142 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get false (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem cf6e81ce35dc6d59a : Universal (edge cbf8dce5acac8e965) 12 :=
  LeafCertificates.relabel cbf8dce5acac8e965 c5b2427cc007e3941 ([0, 3, 2, 4, 5, 1, 10, 11, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

def c7448bd1c2e1f08ec : Rule (edge cca4e684fb4e28d90) :=
  labelled_rule cca4e684fb4e28d90 ce1d2488b8a7876e7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c216d21aca99f7de5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce397396680a1035f : Rule (edge cca4e684fb4e28d90) :=
  labelled_rule cca4e684fb4e28d90 c506505ea77394bb5 c2f3c273f9d50b9a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ca190c863f0c5ff09) (by decide) (by decide)

def cbb203b583c10d2aa : Rule (edge cb4783e5b954299e2) :=
  labelled_rule cb4783e5b954299e2 cd879b4bf1796b8e8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c569c81033bb6d9b4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9f69b0d9e80e35e3 : Rule (edge cf34d7725e5886f19) :=
  labelled_rule cf34d7725e5886f19 c4505d2990c44f6bc c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c19bbb56504fd4bd8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf90edb6c78a2e02f : Universal (edge cfa122af219690bfc) 14 :=
  by_window ([c2483411d6b1ab22b, c8a57bd62eaf3c0fe] : List (Rule (edge cfa122af219690bfc))).get 14 5 0 (by decide) (by decide)

def c6a532e0d4ea09132 : Rule (edge c8184663535f1e7f7) :=
  labelled_rule c8184663535f1e7f7 c506505ea77394bb5 c106708fca15741b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c69fa6104653ca7b5) (by decide) (by decide)

def c9a9efcc47e6d2e47 : Rule (edge c63549862b04a84e7) :=
  labelled_rule c63549862b04a84e7 c293425cbbe488f99 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c31fd632d45a79801) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8ce0f14fe5304bbf : Universal (edge c996d5186ea5eed9c) 20 :=
  by_window ([c083faf1731b7a39d, cb7e334b002be5415, c6631d2a72a975c35] : List (Rule (edge c996d5186ea5eed9c))).get 20 0 8 (by decide) (by decide)

noncomputable def c18964c20231b0e3b : PortOrder.Rule (edge c694bc314cf78b413) :=
  PortOrder.labelled c694bc314cf78b413 (PortOrder.four 0 2 16 0) (PortOrder.four 0 2 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c70ab72bdda2a5292 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf6e31052a120d75e c70ab72bdda2a5292 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7a9b827b73cf5980) (by exact @c63ce3dc3d1824c76) (by exact @c7227043c9b76d235))
    cb98e4e56a94afe2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c694bc314cf78b413.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c70ab72bdda2a5292 c506505ea77394bb5) p)) (cb98e4e56a94afe2c e.1) (cb98e4e56a94afe2c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4d80ca1b56f27e69 : Universal (edge c179338dac11878df) 19 :=
  combine_pieces c179338dac11878df cc41115d31640a09c ca0efb24cf7dab243 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @c531d89ddfd732936) (by exact @cf4fcb45eacd2f88b) (by decide) (by decide)

theorem c90b39cc0030f6ee6 : Universal (edge c5b2bc6372331b1a8) 13 :=
  combine_pieces c5b2bc6372331b1a8 caa9b670edd814cb1 cb7fa4919296f99b1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c834a1ebfbea65086) (by exact @c13bd8c028f36a816) (by decide) (by decide)

def c813ca2b1f067ac66 : Rule (edge c3e141f9a48806c9f) :=
  labelled_rule c3e141f9a48806c9f c333a878e83ea8d96 c2757387ba4853871 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c160c3c8a4d361005) (by decide) (by decide)

def cce42a2f5c365c50b : Rule (edge c8eb2d2350ab95e5e) :=
  labelled_rule c8eb2d2350ab95e5e cb7fa4919296f99b1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c13bd8c028f36a816) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfeb0befccbd8adc6 : Rule (edge c8eb2d2350ab95e5e) :=
  labelled_rule c8eb2d2350ab95e5e c506505ea77394bb5 c82c82381ad0d0a22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c004f419f6c4b2aae) (by decide) (by decide)

def c49dbb6a3ac1e98c0 : Rule (edge c8eb2d2350ab95e5e) :=
  labelled_rule c8eb2d2350ab95e5e c333a878e83ea8d96 c5e8e8bd45cc35183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c3d5b01abe1c22b79) (by decide) (by decide)

def ce4c1d4f9acb326ff : Rule (edge c7e9e9dd0d287ec27) :=
  labelled_rule c7e9e9dd0d287ec27 c333a878e83ea8d96 c86dedf99da032426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c15b0f6fe5938d12f) (by decide) (by decide)

def c09112ce898c85e86 : Rule (edge c095b3da1ddd2ed90) :=
  labelled_rule c095b3da1ddd2ed90 c696e8604e3a8e2cf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c575f33c5efb0a030) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7feba82299deaf9a : Rule (edge c27e04915d62d7b6f) :=
  labelled_rule c27e04915d62d7b6f c4038fb9b25c265fd c2757387ba4853871 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c160c3c8a4d361005) (by decide) (by decide)

def ce8f1d96279c9854d : Rule (edge c55fb23a568796ae8) :=
  labelled_rule c55fb23a568796ae8 c506505ea77394bb5 c753dc4a4e4475ee3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c1a783008de6715dc) (by decide) (by decide)

def c90768723a4fddfa0 : Rule (edge c55fb23a568796ae8) :=
  labelled_rule c55fb23a568796ae8 c4038fb9b25c265fd c5e8e8bd45cc35183 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c3d5b01abe1c22b79) (by decide) (by decide)

def c6f3beb1dd31a7536 : Rule (edge c35321d3db38d619a) :=
  labelled_rule c35321d3db38d619a c4038fb9b25c265fd c86dedf99da032426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c15b0f6fe5938d12f) (by decide) (by decide)

def c270c9970c8206679 : Rule (edge c1da82d3c792a8727) :=
  labelled_rule c1da82d3c792a8727 c23c160a343dda29e c86dedf99da032426 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c15b0f6fe5938d12f) (by decide) (by decide)

theorem c8c9fefd09114fdf8 : Universal (edge cc4e4db32a9fbc529) 11 :=
  LeafCertificates.relabel cc4e4db32a9fbc529 cfdf9afd738369538 ([8, 7, 9, 1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @c4a75a99446309ffa) (by decide)

def c36e1dbab7495ff8d : Rule (edge cc46ee775aa8b1e39) :=
  labelled_rule cc46ee775aa8b1e39 c3fe772e62db25079 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c30f994da8244c4c5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1b8f5bcdd6cd20fa : Rule (edge c285d10e66bf573d0) :=
  labelled_rule c285d10e66bf573d0 c23c160a343dda29e c2757387ba4853871 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c160c3c8a4d361005) (by decide) (by decide)

noncomputable def ce459c7596f8d3d77 : PortOrder.Rule (edge c70043e2fc489ef72) :=
  PortOrder.labelled c70043e2fc489ef72 (PortOrder.four 0 2 16 0) (PortOrder.four 0 2 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c0c5c2a001e600a21 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf6e31052a120d75e c0c5c2a001e600a21 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7a9b827b73cf5980) (by exact @cf71886b66e4b34dc) (by exact @c7227043c9b76d235))
    cb98e4e56a94afe2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70043e2fc489ef72.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e c0c5c2a001e600a21 c506505ea77394bb5) p)) (cb98e4e56a94afe2c e.1) (cb98e4e56a94afe2c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc917e3faec3d9d66 : Rule (edge c5fbc29a3788d6410) :=
  labelled_rule c5fbc29a3788d6410 ccec6f147624ae7c9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c3915ee6b7b0f843f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca6068061f7ffca37 : Universal (edge cfce9992cb9127b7d) 8 :=
  LeafCertificates.relabel cfce9992cb9127b7d c851ea67f6066d784 ([0, 1, 4, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @c8516f48ec7bd556e) (by decide)

def c88f791087d0b1781 : Rule (edge c350a1c06a9d2a5de) :=
  labelled_rule c350a1c06a9d2a5de c333a878e83ea8d96 cfed0c04d4c780fd3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c54ce75d8f0d2d859) (by decide) (by decide)

def cb43dbf5604f999ba : Rule (edge c350a1c06a9d2a5de) :=
  labelled_rule c350a1c06a9d2a5de c506505ea77394bb5 cd98d2b6620d7c8c4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c50a1391eb4d96a4c) (by decide) (by decide)

def c55461a02050839d7 : Rule (edge c396befb880403e3f) :=
  labelled_rule c396befb880403e3f cdf63d40fac41bffd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c0ba4fa7a77902d27) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cafcf9fb524c465e6 : Rule (edge cee0840feb33d6320) :=
  labelled_rule cee0840feb33d6320 c4038fb9b25c265fd c794be7898d8cac03 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c7300c6e612ebdc9e) (by decide) (by decide)

def cbccb34ef8adfb85c : Rule (edge cee0840feb33d6320) :=
  labelled_rule cee0840feb33d6320 c506505ea77394bb5 c89fd61fdf89d2860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c14e7f99fa8d4166f) (by decide) (by decide)

def c45c307ac74f934a1 : Rule (edge c3a01ae4666f92916) :=
  labelled_rule c3a01ae4666f92916 cfe2a23d613689847 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c47e34d6455be791b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8059595fd700b5cd : Rule (edge c0df5160dfe9872b5) :=
  labelled_rule c0df5160dfe9872b5 c333a878e83ea8d96 cf9ec29f99013da9b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c19c39374f5a4379c) (by decide) (by decide)

def c72803eada85e40e7 : Rule (edge c36fbcc6073ab32a0) :=
  labelled_rule c36fbcc6073ab32a0 c333a878e83ea8d96 cdfd61b79f058d0e8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cf57c07a76de960bd) (by decide) (by decide)

theorem ca2a746d3ae69b3f0 : Universal (edge c9f3b6584f5018e94) 8 :=
  LeafCertificates.relabel c9f3b6584f5018e94 c851ea67f6066d784 ([5, 6, 7, 2, 3, 4, 0, 1]).get true (by decide) (by decide) (by exact @c8516f48ec7bd556e) (by decide)

theorem caa9ac19e55c0cf02 : Universal (edge cf9159156318b8aec) 12 :=
  LeafCertificates.relabel cf9159156318b8aec c5eae2b08ab6c43da ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11]).get false (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

theorem cc882245f37ed3210 : Universal (edge cf057b2a3e05d5e74) 13 :=
  LeafCertificates.relabel cf057b2a3e05d5e74 c62611521a2e03098 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 1, 10, 11, 12]).get false (by decide) (by decide) (by exact @c6c1660ded6b9a9bf) (by decide)

theorem c7649ea28c5f1cbfb : Universal (edge c677b52ceae960c9d) 12 :=
  LeafCertificates.relabel c677b52ceae960c9d c27f5d0888828a199 ([2, 1, 3, 4, 6, 5, 7, 8, 0, 9, 10]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem ca63f760a88837e76 : Universal (edge cf1b964e4ef9b392e) 12 :=
  LeafCertificates.relabel cf1b964e4ef9b392e c5b2427cc007e3941 ([0, 7, 6, 8, 9, 1, 10, 11, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

def cea27357b0e84f54b : Rule (edge c4ea8858c7f33a06a) :=
  labelled_rule c4ea8858c7f33a06a c03b28a534c5d34ec c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c462ff2b892a8758a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6e26dfce89c83e29 : Universal (edge c9b63a57f3f0c70b2) 16 :=
  LeafCertificates.relabel c9b63a57f3f0c70b2 c4b10e91dadccae49 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cc079161383afedbe) (by decide)

theorem cbb9092c6787bb02b : Universal (edge ce08d0261aee4e68d) 13 :=
  combine_pieces ce08d0261aee4e68d caa9b670edd814cb1 c87e765613c40d0fe ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c834a1ebfbea65086) (by exact @c15beef27f1f15917) (by decide) (by decide)

theorem c8f3f0ede237b1934 : Universal (edge cdba9a600805983a8) 8 :=
  LeafCertificates.relabel cdba9a600805983a8 c2757387ba4853871 ([3, 4, 5, 2, 0, 1, 6]).get true (by decide) (by decide) (by exact @c160c3c8a4d361005) (by decide)

def cdcd498e06ad179f9 : Rule (edge cea9261e745a812cf) :=
  labelled_rule cea9261e745a812cf c506505ea77394bb5 ca6d80861453e8731 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cb23943b8de263852) (by decide) (by decide)

def cf5301488ea8ffa9c : Rule (edge c7f0d9d41034f0264) :=
  labelled_rule c7f0d9d41034f0264 c506505ea77394bb5 c475eaac545415113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c3bf22d74aad4aa47) (by decide) (by decide)

theorem c57823b3789e2196f : Universal (edge c3f3bc9d27c8e2997) 16 :=
  by_window ([c579d34202f6d6a7f, c47321d42b148a2e6] : List (Rule (edge c3f3bc9d27c8e2997))).get 16 2 6 (by decide) (by decide)

def c7a7cef0791716079 : Rule (edge c46e7c36033359cc1) :=
  labelled_rule c46e7c36033359cc1 c2acc9b1f04d33df4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c2f4503151abdb040) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca8997081511104ab : Rule (edge c6bde2a3c2f7292dd) :=
  labelled_rule c6bde2a3c2f7292dd c53cd90a8dddca066 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cc5b5504cee371d06) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd608e3375151f5e6 : Universal (edge c5eda35e51728e661) 8 :=
  LeafCertificates.relabel c5eda35e51728e661 c851ea67f6066d784 ([5, 6, 7, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @c8516f48ec7bd556e) (by decide)

def c58e667285fa5d961 : Rule (edge c6649d0dbf2d7e9fd) :=
  labelled_rule c6649d0dbf2d7e9fd c333a878e83ea8d96 ce840327fde66e9c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c2141ac28bacf4936) (by decide) (by decide)

def ced336cc839f6d0cc : Rule (edge c971c9f147fe976f1) :=
  labelled_rule c971c9f147fe976f1 c1fbf6d32ad0cb882 c5920c1f4104867f2 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 13 (by exact @cb9ea8b28f7e03af2) (by exact @c7bcb334011092782) (by decide) (by decide)

theorem c6986d309f642aaca : Universal (edge c212739109ee195e0) 17 :=
  by_window ([cfa1c97eaf5b183cc] : List (Rule (edge c212739109ee195e0))).get 17 3 6 (by decide) (by decide)

theorem ca57131301a03d7b5 : Universal (edge c89b3f15d881119c2) 12 :=
  LeafCertificates.relabel c89b3f15d881119c2 cff45595defe678a4 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11]).get true (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem ce77340953530913c : Universal (edge c003055e423ecf131) 13 :=
  LeafCertificates.relabel c003055e423ecf131 ca2d3676af074cf83 ([12, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11, 0]).get true (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem c62dabae69e4b452e : Universal (edge c83d24d45fb6d6aa8) 12 :=
  LeafCertificates.relabel c83d24d45fb6d6aa8 ce53dbd5099375142 ([2, 1, 3, 4, 6, 5, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

noncomputable def ca458234942ed80f5 : PortOrder.Rule (edge c4f2e55b7a784c25f) :=
  PortOrder.labelled c4f2e55b7a784c25f (PortOrder.four 0 2 12 0) (PortOrder.four 0 2 14 0) (PortOrder.four 0 14 14 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c787ff2052f75526e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c787ff2052f75526e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c6443de7b5fd55bac) (by exact @c7227043c9b76d235))
    ca834670e74431fa4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f2e55b7a784c25f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c787ff2052f75526e c506505ea77394bb5) p)) (ca834670e74431fa4 e.1) (ca834670e74431fa4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c9e52ec18dd8477e1 : Universal (edge c6db4c105a3af3fcb) 15 :=
  LeafCertificates.relabel c6db4c105a3af3fcb c0ebc8da2b5a41e6c ([5, 4, 6, 7, 9, 8, 10, 11, 0, 1, 2, 3, 12]).get false (by decide) (by decide) (by exact @c7c78b6f2f33db192) (by decide)

theorem caedd790014af63bc : Universal (edge c39a70d8ca2dfa107) 14 :=
  LeafCertificates.relabel c39a70d8ca2dfa107 c67996fa3f11938e2 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cd3dd95aa256ca23e) (by decide)

theorem c66fdddda71b526ce : Universal (edge cfe5216a590f46492) 16 :=
  by_window ([c534cad54fe2177f2, ce930779e2755660d] : List (Rule (edge cfe5216a590f46492))).get 16 0 6 (by decide) (by decide)

theorem cc32c0ec9643ad4b8 : Universal (edge cc2c22b08e8f2b011) 15 :=
  LeafCertificates.relabel cc2c22b08e8f2b011 c85b7e23e6b1ee20c ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c494aab20d17c5f9e) (by decide)

theorem c5a879ae19e33b8fb : Universal (edge c44fcad4e969bd31e) 19 :=
  combine_pieces c44fcad4e969bd31e cc41115d31640a09c c773baf7adc296f32 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @c531d89ddfd732936) (by exact @c40082feee941cce2) (by decide) (by decide)

theorem c5c36ee89e8b864fb : Universal (edge cfe6173e6c623ddb6) 13 :=
  LeafCertificates.relabel cfe6173e6c623ddb6 ccc1eb71d24391c82 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @c089949a5063fd581) (by decide)

theorem ca9873ade3cbefe24 : Universal (edge c5b36bd51447a1b25) 14 :=
  LeafCertificates.relabel c5b36bd51447a1b25 c60810a297eaa9d92 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf9be8ef999b106d5) (by decide)

theorem c77e12df4bdd70557 : Universal (edge ced680092e47aa9d6) 15 :=
  LeafCertificates.relabel ced680092e47aa9d6 c9998848295fa9af8 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c0865dcfedc9ab2e4) (by decide)

theorem cf6cb1c5c8cba97ed : Universal (edge cb4ed5ad5bcbc7d8c) 16 :=
  LeafCertificates.relabel cb4ed5ad5bcbc7d8c c5328d561eb473d86 ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c959c07bdb7751dc9) (by decide)

theorem cd9ef97b10a637052 : Universal (edge c70189e8ab2b05af0) 14 :=
  LeafCertificates.relabel c70189e8ab2b05af0 cc49a469a2f371ed5 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cbd66d3d5a88c299d) (by decide)

theorem ca923cd1899ba2a6e : Universal (edge c1df64c1ae5b6cafc) 15 :=
  LeafCertificates.relabel c1df64c1ae5b6cafc c13431cfcb89f9d74 ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13]).get false (by decide) (by decide) (by exact @c3d9dd5d49e08c3fc) (by decide)

theorem c4fb008811679c2d5 : Universal (edge c0c0ec6d4dfde274f) 16 :=
  LeafCertificates.relabel c0c0ec6d4dfde274f c5824973d0664d3d8 ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c53d5390b4b5de280) (by decide)

theorem c5c99dd09c3df8e18 : Universal (edge c506251a8e6bfb526) 15 :=
  LeafCertificates.relabel c506251a8e6bfb526 cbb51183791921b3c ([2, 1, 3, 4, 5, 11, 12, 13, 9, 0, 10, 6, 7, 8]).get true (by decide) (by decide) (by exact @c621dab49bddb5cfe) (by decide)

theorem cd6ca3a855b3f984c : Universal (edge c3327957577f5c7a5) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3327957577f5c7a5))).get ([c4ebe7a60f78a54c0, c8fff97773411593d] : List (PortOrder.Rule (edge c3327957577f5c7a5))).get 22 11 (by decide) (by decide) (by decide)

theorem c0aa64fc4194a3cd3 : Universal (edge c60b5b61dad8638ec) 12 :=
  LeafCertificates.relabel c60b5b61dad8638ec c27f5d0888828a199 ([2, 1, 3, 4, 6, 5, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem s61r0t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 0 0) 30 :=
  SingleCatalog.placed _ c25aba550ec47c7db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c33d8604fd36f8ba9) (by decide)

theorem s61r1t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 1 0) 32 :=
  SingleCatalog.placed _ c180e0aa2381605e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c4d225fafc5dfb351) (by decide)

theorem c8c6cb9f7ef8b203e : Universal (edge c3e1c9a009ddd120f) 14 :=
  LeafCertificates.relabel c3e1c9a009ddd120f c343530a9fa0d6937 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @c690dce94fdcf599e) (by decide)

theorem s61r5t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 5 0) 40 :=
  SingleCatalog.placed _ c659635ffe56ba946 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cafb31d5e7b4b05f2) (by decide)

theorem c6580d5a1887dc6b3 : Universal (edge c5173168a63198406) 13 :=
  LeafCertificates.relabel c5173168a63198406 cc9918a81ea163407 ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

theorem cff8702c8a449c072 : Universal (edge c5f6e2cbf0d5a982e) 14 :=
  LeafCertificates.relabel c5f6e2cbf0d5a982e c31e4c9a5122f5eeb ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @ce2c3791a3666591a) (by decide)

theorem c21bab1773248948c : Universal (edge c167e44f77ce5f822) 15 :=
  LeafCertificates.relabel c167e44f77ce5f822 c99764c077985db3a ([6, 5, 7, 8, 1, 2, 3, 4, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c08ceb1db493ed678) (by decide)

theorem c1ca8a983483bb8f4 : Universal (edge c5c90f653220c0779) 16 :=
  LeafCertificates.relabel c5c90f653220c0779 c72ef18244b40c45a ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cae2241eb437b4492) (by decide)

theorem cce9c0afb84094246 : Universal (edge ce743d0c9cb8b6502) 15 :=
  LeafCertificates.relabel ce743d0c9cb8b6502 cd357806a88ebc508 ([0, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13]).get false (by decide) (by decide) (by exact @cacf84c17cdf945f4) (by decide)

theorem c095470d21b3ea8cd : Universal (edge c76804351f0d60883) 16 :=
  LeafCertificates.relabel c76804351f0d60883 cd2e55709167534e2 ([0, 1, 2, 3, 7, 8, 9, 10, 5, 4, 6, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cf449d1501a762e8f) (by decide)

theorem c6d042f9ad1f81e7f : Universal (edge c609709a00509337a) 15 :=
  LeafCertificates.relabel c609709a00509337a c2427908969e8320f ([2, 1, 3, 4, 5, 11, 12, 13, 9, 0, 10, 6, 7, 8]).get true (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

theorem c6aee46c7da22665f : Universal (edge c42dfb9361a46d2db) 12 :=
  LeafCertificates.relabel c42dfb9361a46d2db c5b2427cc007e3941 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem cce28012df8d9b447 : Universal (edge cf0105718836103ec) 13 :=
  LeafCertificates.relabel cf0105718836103ec caa4a918809db4dc3 ([12, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c602795b04db51cdc : Universal (edge c2a067e12a4f4ced5) 12 :=
  LeafCertificates.relabel c2a067e12a4f4ced5 c78d47a8e9917fd50 ([2, 1, 3, 4, 6, 5, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c6977c4d22b7d3ad5 : Universal (edge c8a486646a9f179b6) 8 :=
  LeafCertificates.relabel c8a486646a9f179b6 c02f0697c085855b0 ([0, 1, 4, 5, 6, 7, 2, 3]).get true (by decide) (by decide) (by exact @cd5ec8708f7a2c3dc) (by decide)

theorem c6d1123c8b96cddd8 : Universal (edge c57eb3b232a4fd9da) 13 :=
  LeafCertificates.relabel c57eb3b232a4fd9da c875f1e58602ed998 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cd845e86cda0eaea9) (by decide)

theorem c8104ea7589a3aa44 : Universal (edge cd43aedaa935ddbf3) 13 :=
  LeafCertificates.relabel cd43aedaa935ddbf3 c4ad0abe317c70f7b ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cb749a47362d6dd38) (by decide)

theorem c6d24439eb373d7c4 : Universal (edge c50e1887d79b242ae) 14 :=
  LeafCertificates.relabel c50e1887d79b242ae c3e6487ef4db59851 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf5ead38d9358485f) (by decide)

theorem c26cf0978a540612f : Universal (edge cab21c5b1e6ead5c3) 15 :=
  LeafCertificates.relabel cab21c5b1e6ead5c3 c8932e7373d7e02fc ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c1b4b7de897a987d4) (by decide)

theorem c5167c28d316e5671 : Universal (edge cb492f1e3c63e157a) 16 :=
  LeafCertificates.relabel cb492f1e3c63e157a cc9f46d9c48448070 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c0c45c1b467b1b87e) (by decide)

theorem c797e494a08674aa4 : Universal (edge c2e2d539948ce14b5) 14 :=
  LeafCertificates.relabel c2e2d539948ce14b5 ceeed238d9d1b0881 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @c8ea35e0a7df8af21) (by decide)

theorem c0e3b7d460cb9c94d : Universal (edge cb8ea5089230c7892) 15 :=
  LeafCertificates.relabel cb8ea5089230c7892 cceedb13ec03da896 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c63d8278837271dfa) (by decide)

theorem c65d7127b3642e3d7 : Universal (edge ce6ce17dd5b2441f4) 16 :=
  LeafCertificates.relabel ce6ce17dd5b2441f4 c40f69b94a6c6a7ae ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cbc8504fcaa836f39) (by decide)

theorem c5b846ffa96db23cb : Universal (edge cd4981e77df3fc430) 15 :=
  LeafCertificates.relabel cd4981e77df3fc430 c2427908969e8320f ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

theorem caecac339c1a754e0 : Universal (edge c9a9ffac3466fd3f2) 12 :=
  LeafCertificates.relabel c9a9ffac3466fd3f2 c78d47a8e9917fd50 ([6, 5, 7, 8, 2, 1, 3, 4, 9, 0, 10]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c71b750d2d1e02dc1 : Universal (edge c562addf86560c517) 12 :=
  LeafCertificates.relabel c562addf86560c517 c5b2427cc007e3941 ([0, 7, 6, 8, 9, 3, 2, 4, 5, 10, 1, 11]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c58c8d770e4086f96 : Universal (edge c24b2096a9bbb7b2e) 13 :=
  LeafCertificates.relabel c24b2096a9bbb7b2e caa4a918809db4dc3 ([0, 7, 6, 8, 9, 3, 2, 4, 5, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c7a2452107412eeb1 : Universal (edge c9b171a8941068053) 12 :=
  LeafCertificates.relabel c9b171a8941068053 c78d47a8e9917fd50 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

def c40ce39eb16fe1471 : Rule (edge c6e2dc833c15756e2) :=
  labelled_rule c6e2dc833c15756e2 c506505ea77394bb5 c4f9560cac8763813 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c9b6a9f8fe60f2f7c) (by decide) (by decide)

def c7a4d84bc5ed1b726 : Rule (edge ce0e890f3635f5a20) :=
  labelled_rule ce0e890f3635f5a20 c3446c76a7ebf753b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c10920b4ddf72c88c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4af650b95a53ef3f : Universal (edge ca9694499bbe3f2cf) 13 :=
  LeafCertificates.relabel ca9694499bbe3f2cf c3fbf778d0786516b ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @ccdb0585be39a4033) (by decide)

theorem c4eb5dca80a53bb7d : Universal (edge c4c757b4a4b890970) 14 :=
  LeafCertificates.relabel c4c757b4a4b890970 c7e8b5f5cbbb3148d ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cc2f186eb0857f0dc) (by decide)

theorem cc60ab7e623888e10 : Universal (edge cab8bd1161f93f598) 15 :=
  LeafCertificates.relabel cab8bd1161f93f598 cf2b4fe7c17995d1b ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @cb54159f35f6695aa) (by decide)

theorem c610f3aa905c9b71a : Universal (edge ccf971bfb59863466) 16 :=
  LeafCertificates.relabel ccf971bfb59863466 c00e124c23d3aefd5 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c05fe8e95d4cba7b2) (by decide)

theorem c93ea7e78d67a030c : Universal (edge c7ce4e932cde5c2a2) 14 :=
  LeafCertificates.relabel c7ce4e932cde5c2a2 c66bc1ddcd9559a2e ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cb58abc78f39d7ae5) (by decide)

theorem c699152a36c14553b : Universal (edge c030c6f6d42f96447) 15 :=
  LeafCertificates.relabel c030c6f6d42f96447 c0e21b24fc48c7e65 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c26db5f3ed9c1dfc7) (by decide)

theorem c354b5518abf356b8 : Universal (edge c27421a4b97358ed8) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c27421a4b97358ed8))).get ([c50ae57b7ebc2b884] : List (PortOrder.Rule (edge c27421a4b97358ed8))).get 22 11 (by decide) (by decide) (by decide)

theorem cc50b40f9c834c317 : Universal (edge c57545d6092e75018) 12 :=
  LeafCertificates.relabel c57545d6092e75018 c5eae2b08ab6c43da ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

theorem c44b95c147e37d1f4 : Universal (edge c60838ae72412fa25) 13 :=
  LeafCertificates.relabel c60838ae72412fa25 c62611521a2e03098 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @c6c1660ded6b9a9bf) (by decide)

theorem c0f259cd58eac3af3 : Universal (edge cb96d04c91d2cd4c4) 12 :=
  LeafCertificates.relabel cb96d04c91d2cd4c4 c27f5d0888828a199 ([2, 1, 3, 4, 6, 5, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem cfde4c2518f8cb872 : Universal (edge cfcbd6fdf833907cd) 12 :=
  LeafCertificates.relabel cfcbd6fdf833907cd c5b2427cc007e3941 ([0, 7, 6, 8, 9, 2, 3, 4, 5, 10, 1, 11]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

def ce5be54ae1a38db38 : Rule (edge ca57ea8d02cee7ab7) :=
  labelled_rule ca57ea8d02cee7ab7 cba6782b82ca3e4bc c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cdaced28abdb4b7c9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c70c014e40c336485 : Rule (edge ca57ea8d02cee7ab7) :=
  labelled_rule ca57ea8d02cee7ab7 c506505ea77394bb5 c66d2fc24682edb5f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c75c59e19ac6e26d9) (by decide) (by decide)

def c22dfe0a16fd64a15 : Rule (edge caa91047df0ef5f6a) :=
  labelled_rule caa91047df0ef5f6a c7675cda4abb84be0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cdaee973ac2d807d5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c98dc201cdd8d45a5 : Rule (edge c5b4921c580cf1637) :=
  labelled_rule c5b4921c580cf1637 c4b145fa15b3d52c5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c0947c4af3874ea59) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c540efe65ec45659f : Rule (edge cf684dc7788524fbe) :=
  labelled_rule cf684dc7788524fbe cef74f72cdc39c3a3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c9b9e39492b3a9284) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c3204721b60c74d71 : PortOrder.Rule (edge c6c93d85448035632) :=
  PortOrder.labelled c6c93d85448035632 (PortOrder.four 0 2 16 0) (PortOrder.four 0 2 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c70ab72bdda2a5292 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c70ab72bdda2a5292 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c63ce3dc3d1824c76) (by exact @c7227043c9b76d235))
    c75a7233a03f42efb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c93d85448035632.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c70ab72bdda2a5292 c506505ea77394bb5) p)) (c75a7233a03f42efb e.1) (c75a7233a03f42efb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c840c6013af2b8d87 : Universal (edge c1b5915b8b0dbf27e) 9 :=
  LeafCertificates.relabel c1b5915b8b0dbf27e c87e765613c40d0fe ([0, 4, 5, 6, 7, 2, 1, 3, 8]).get false (by decide) (by decide) (by exact @c15beef27f1f15917) (by decide)

def cd472373f732a4a86 : Rule (edge c4ce9c0f27587c0e0) :=
  labelled_rule c4ce9c0f27587c0e0 c1e7272c96cab6e61 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cb305275bcc01edc8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6e7b3cecd39ae76b : Universal (edge c130e03f89ddf4a98) 16 :=
  by_window ([c190230b336941073, c4a48025c25d89bba] : List (Rule (edge c130e03f89ddf4a98))).get 16 0 8 (by decide) (by decide)

def c55ac2be6d60db9cd : Rule (edge c7462eb297ffd9ed3) :=
  labelled_rule c7462eb297ffd9ed3 ce2370f8d57e2c1ef c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c73b0b965acb9eaa7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c321b7b60efb784c5 : Rule (edge c7462eb297ffd9ed3) :=
  labelled_rule c7462eb297ffd9ed3 c23c160a343dda29e c2ffba145fcde2e20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 16 (by exact @c3eac7d81e22cfc6b) (by exact @cd72a51de215a6307) (by decide) (by decide)

noncomputable def cca8afbce52f910c6 : PortOrder.Rule (edge c0955f2d8aa7853cf) :=
  PortOrder.labelled c0955f2d8aa7853cf (PortOrder.four 0 2 16 0) (PortOrder.four 0 2 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c0c5c2a001e600a21 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c0c5c2a001e600a21 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cf71886b66e4b34dc) (by exact @c7227043c9b76d235))
    c75a7233a03f42efb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0955f2d8aa7853cf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c0c5c2a001e600a21 c506505ea77394bb5) p)) (c75a7233a03f42efb e.1) (c75a7233a03f42efb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbf14aa5e7bf89d0f : Universal (edge c4843ae8dfcca148a) 14 :=
  LeafCertificates.relabel c4843ae8dfcca148a c53cd90a8dddca066 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 6, 5, 7, 12, 13]).get false (by decide) (by decide) (by exact @cc5b5504cee371d06) (by decide)

theorem cf3b5856abe90384d : Universal (edge c488917f470c49eef) 16 :=
  by_window ([c33830a7927d6ece0, c5a5dae9b3f5585c5] : List (Rule (edge c488917f470c49eef))).get 16 0 8 (by decide) (by decide)

def c5d7cf905fbd083b2 : Rule (edge c153b3d2def4c6c1f) :=
  labelled_rule c153b3d2def4c6c1f c94d9b352f29f7163 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @ced141201e507847e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1edb8c98fb6a6d76 : Rule (edge c15d7ad179ad51b12) :=
  labelled_rule c15d7ad179ad51b12 c4038fb9b25c265fd c378c1f1422d302ec ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c9f04a955450318ef) (by decide) (by decide)

def c2fa427883f1f597a : Rule (edge c153b3d2def4c6c1f) :=
  labelled_rule c153b3d2def4c6c1f c4038fb9b25c265fd c0825bc8ca1e7fc5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 3]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @c53e6bcb12f5cf328) (by decide) (by decide)

def c019b492d225063ed : Rule (edge cf24b2edfa8e06b58) :=
  labelled_rule cf24b2edfa8e06b58 c4d5a4a9d8a77ad77 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c227fad173645c6a0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cab3da8b78486455f : Rule (edge cf24b2edfa8e06b58) :=
  labelled_rule cf24b2edfa8e06b58 c333a878e83ea8d96 c32d8ff5e4ccb80ea ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c34ddf492e1d2eb75) (by decide) (by decide)

def ce1dd2fe850fc9f5d : Rule (edge c0f4d735e87830fcd) :=
  labelled_rule c0f4d735e87830fcd c333a878e83ea8d96 c5025992f73177576 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c824f60efa8cfd31e) (by decide) (by decide)

theorem c974b033dd3aec954 : Universal (edge c101bd48c233244d3) 12 :=
  LeafCertificates.relabel c101bd48c233244d3 ce53dbd5099375142 ([2, 1, 3, 4, 6, 5, 7, 8, 9, 0, 10]).get false (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

def c135956bb6d714647 : Rule (edge c16b81b85ff11cbcd) :=
  labelled_rule c16b81b85ff11cbcd c506505ea77394bb5 c2a4265dec4843ede ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c4b20ed52e0a2ad1c) (by decide) (by decide)

theorem c6754e3b4bf58aa0b : Universal (edge c56b9ebda177a636f) 12 :=
  LeafCertificates.relabel c56b9ebda177a636f cff45595defe678a4 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem ceed877c3e68269ee : Universal (edge c759e0ebbcbe4d842) 13 :=
  LeafCertificates.relabel c759e0ebbcbe4d842 ca2d3676af074cf83 ([0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 1, 11, 12]).get false (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem ca947c01531931cb8 : Universal (edge c93fd40d871ae5207) 12 :=
  LeafCertificates.relabel c93fd40d871ae5207 c5b2427cc007e3941 ([0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 1, 11]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem ccc5c88ae73ef2872 : Universal (edge c5db17977e89b8b95) 16 :=
  by_window ([cb9f5b52a1841bb79, c18ceb043af06d806, c58cd809a7f618756] : List (Rule (edge c5db17977e89b8b95))).get 16 0 8 (by decide) (by decide)

def ce7cdaf7005b4a3b8 : Rule (edge c54f7c4d6ea5a0e5c) :=
  labelled_rule c54f7c4d6ea5a0e5c cda50d701eeacb210 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c4d9bc82a44f57599) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca2aa471f4f5eee1a : Universal (edge c70bb96f41f680755) 16 :=
  LeafCertificates.relabel c70bb96f41f680755 cbfb9dc90a76091e0 ([2, 1, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c6b85abaf7c865ac2) (by decide)

theorem cc9a42f386be72fb1 : Universal (edge c3ff13f48ddb14382) 10 :=
  by_window ([ce8cc327f07d54862, c014041c9c255080c, c7075e5154a8d8e24] : List (Rule (edge c3ff13f48ddb14382))).get 10 0 5 (by decide) (by decide)

theorem c78f9026e93843909 : Universal (edge cdcfa815dbd197dde) 16 :=
  by_window ([c48da454111604425, cc71355c3b71ca446] : List (Rule (edge cdcfa815dbd197dde))).get 16 2 6 (by decide) (by decide)

theorem c18801f2abf17d6b9 : Universal (edge c98e11da9736924cf) 20 :=
  by_window ([c9ce83af3547c75d8, c456f2656c275e62c] : List (Rule (edge c98e11da9736924cf))).get 20 2 8 (by decide) (by decide)

theorem ceb72e52793973f9c : Universal (edge c6cb6a153f72e3496) 14 :=
  LeafCertificates.relabel c6cb6a153f72e3496 ccec6f147624ae7c9 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 6, 5, 7, 12, 13]).get false (by decide) (by decide) (by exact @c3915ee6b7b0f843f) (by decide)

theorem ca70efd96aca7caae : Universal (edge cf9bbe09a6b85e423) 8 :=
  LeafCertificates.relabel cf9bbe09a6b85e423 c2a4265dec4843ede ([0, 1, 2, 5, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @c4b20ed52e0a2ad1c) (by decide)

def cbfce90d7e0190e59 : Rule (edge c86143e4ea97c59c4) :=
  labelled_rule c86143e4ea97c59c4 c519ee6d2050dffad c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @ccd8488751fa6878a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce5ce62fe9a40ba57 : Universal (edge c636f4c9ca02a77ed) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c636f4c9ca02a77ed))).get ([c8a3cba1b3b835a0c] : List (PortOrder.Rule (edge c636f4c9ca02a77ed))).get 22 11 (by decide) (by decide) (by decide)

theorem c9e737227b8beab7a : Universal (edge ca5c1abfaf4d6934d) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca5c1abfaf4d6934d))).get ([ce145c173f933b4be] : List (PortOrder.Rule (edge ca5c1abfaf4d6934d))).get 24 12 (by decide) (by decide) (by decide)

theorem c705581a2b444611c : Universal (edge c9cff99eb72d2ba15) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9cff99eb72d2ba15))).get ([cd856c7b11940547b] : List (PortOrder.Rule (edge c9cff99eb72d2ba15))).get 26 13 (by decide) (by decide) (by decide)

theorem cd93393b0a7aedae5 : Universal (edge c92bf3bf4e741d02f) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c92bf3bf4e741d02f))).get ([cef07251311f8667e] : List (PortOrder.Rule (edge c92bf3bf4e741d02f))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def cf5e3e03a37fc645f : PortOrder.Rule (edge c2334b79d0a71fe0c) :=
  PortOrder.labelled c2334b79d0a71fe0c (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c892aad55cfb8d8f5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c892aad55cfb8d8f5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cd907f8cf7348ad26) (by exact @c7227043c9b76d235))
    cf150335a12a936fe (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2334b79d0a71fe0c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c892aad55cfb8d8f5 c506505ea77394bb5) p)) (cf150335a12a936fe e.1) (cf150335a12a936fe e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3df23b538dd0d756 : PortOrder.Rule (edge c00e1701ce8e9c6b8) :=
  PortOrder.labelled c00e1701ce8e9c6b8 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c01e2bb6afdafa860 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c01e2bb6afdafa860 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cfa7b51deb05d1888) (by exact @c7227043c9b76d235))
    c4acb8be8b604bcf8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c00e1701ce8e9c6b8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c01e2bb6afdafa860 c506505ea77394bb5) p)) (c4acb8be8b604bcf8 e.1) (c4acb8be8b604bcf8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9cb8f187ef411763 : PortOrder.Rule (edge cac86e9cb0005fbd9) :=
  PortOrder.labelled cac86e9cb0005fbd9 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cca2cea911a692483 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cca2cea911a692483 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cda260e26b445a57d) (by exact @c7227043c9b76d235))
    c710eda5fca966be7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac86e9cb0005fbd9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cca2cea911a692483 c506505ea77394bb5) p)) (c710eda5fca966be7 e.1) (c710eda5fca966be7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cccb440a3969bd9c6 : PortOrder.Rule (edge c66793f44eb0a246f) :=
  PortOrder.labelled c66793f44eb0a246f (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ca94c53015539b57a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 ca94c53015539b57a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c4fda4138b6609e31) (by exact @c7227043c9b76d235))
    c72a58bc9d7885aad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c66793f44eb0a246f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ca94c53015539b57a c506505ea77394bb5) p)) (c72a58bc9d7885aad e.1) (c72a58bc9d7885aad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd21574b1c3cb2432 : PortOrder.Rule (edge c6c1ad6df8939650b) :=
  PortOrder.labelled c6c1ad6df8939650b (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 18 17 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c8c0077b631891479 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c8c0077b631891479 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ce73b1d82cc4d8fb8) (by exact @c7227043c9b76d235))
    c38a721ad22694455 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6c1ad6df8939650b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c8c0077b631891479 c506505ea77394bb5) p)) (c38a721ad22694455 e.1) (c38a721ad22694455 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ce1e892674ba2e42a : Rule (edge c2b30ac6118967297) :=
  labelled_rule c2b30ac6118967297 c3f012eb1a9a72545 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c37b7078c1a9ea238) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0f575854170c5c09 : Rule (edge c2b30ac6118967297) :=
  labelled_rule c2b30ac6118967297 c506505ea77394bb5 cd91dde219eada20c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c3ba1ab65e878d0f2) (by decide) (by decide)

theorem cbe5a0e2f3ec4d0cd : Universal (edge c7f3268912eff58f6) 14 :=
  LeafCertificates.relabel c7f3268912eff58f6 caeb68b79109ec37f ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c4cd39b3f7a6e9647) (by decide)

def c36a8b37e8c617204 : Rule (edge c93f6191c9591cf32) :=
  labelled_rule c93f6191c9591cf32 c506505ea77394bb5 cc19ad976470ed717 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cae0b225e563c4b23) (by decide) (by decide)

def ca953eb73022da7e5 : Rule (edge cfd1bcff24164a5bd) :=
  labelled_rule cfd1bcff24164a5bd c79404546239cd716 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @cf89e9dc5568ca50b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdb7cb31134cfd4de : Rule (edge c74b5ed804456a38f) :=
  labelled_rule c74b5ed804456a38f c506505ea77394bb5 c55ff07dc62120d31 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @ce7480b3a1a65b55c) (by decide) (by decide)

def cd27ecf0a48dba680 : Rule (edge cf444714d7427b2cd) :=
  labelled_rule cf444714d7427b2cd cebed4a9f3ba3695a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cf95eb59f11fa1e84) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca94c17d2b4c39ea3 : Rule (edge c8a1b5bad1b634a13) :=
  labelled_rule c8a1b5bad1b634a13 c506505ea77394bb5 cb1e78dc5e521d4e9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c97c00fa072aac898) (by decide) (by decide)

def c33ddf340e882923f : Rule (edge c70c0a15286025d90) :=
  labelled_rule c70c0a15286025d90 cc41115d31640a09c cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c5e12351aeadbf0fd : Universal (edge cb5004d0e26c0b498) 14 :=
  LeafCertificates.relabel cb5004d0e26c0b498 c2e24559afd291933 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cf8e56d1abc4f71f2) (by decide)

def c43f29af570fcb6fd : Rule (edge c6c50706399fda6c1) :=
  labelled_rule c6c50706399fda6c1 cdd62d365fc5fa786 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c5ad26a494618bc83) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3e14dbcaadc6fa16 : Universal (edge ca476cb822cd05a11) 12 :=
  LeafCertificates.relabel ca476cb822cd05a11 c5add4d7cf61164f5 ([0, 5, 6, 7, 8, 9, 3, 2, 1, 4, 10, 11]).get false (by decide) (by decide) (by exact @cb7fec98db3983a67) (by decide)

def c0a1e8c3044273a13 : Rule (edge c7bc2f5810a85cd04) :=
  labelled_rule c7bc2f5810a85cd04 c05e53a8cee0d9f04 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c6caa1092705c121d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb9f710a21228558b : Universal (edge cc8fea9abce173df2) 14 :=
  LeafCertificates.relabel cc8fea9abce173df2 c73a261effe60764e ([0, 5, 6, 7, 8, 9, 3, 2, 1, 4, 10, 11, 12]).get false (by decide) (by decide) (by exact @cac993d57d2e571a0) (by decide)

theorem c230406ece02a3963 : Universal (edge c08567c98f7f04e6e) 12 :=
  by_window ([ccdda04a7178c849d] : List (Rule (edge c08567c98f7f04e6e))).get 12 0 6 (by decide) (by decide)

theorem c56adaf99a1375e5a : Universal (edge c133c5004b6e804b4) 12 :=
  LeafCertificates.relabel c133c5004b6e804b4 c07e99a2341da8117 ([1, 0, 3, 4, 5, 6, 2, 7]).get true (by decide) (by decide) (by exact @ce7589ab2243a38fc) (by decide)

theorem c61504ea30993b09c : Universal (edge c3815394694db80d3) 15 :=
  LeafCertificates.relabel c3815394694db80d3 cb6bffbdd9d18e521 ([0, 5, 6, 7, 8, 9, 3, 2, 1, 4, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf9d4c8939fa743cd) (by decide)

theorem c5440e80895af2edc : Universal (edge cd246813b55ee4f06) 21 :=
  combine_pieces cd246813b55ee4f06 c5920c1f4104867f2 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c7bcb334011092782) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

theorem cdec4b43fead5f1ce : Universal (edge c07a996e0c5cab6c1) 16 :=
  combine_pieces c07a996e0c5cab6c1 c5920c1f4104867f2 c219548f665b0264b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c7bcb334011092782) (by exact @c87f355a3fb1d1188) (by decide) (by decide)

theorem c9f6ed4013f9e3745 : Universal (edge c2737c131aef2ca3e) 22 :=
  by_window ([c46a289b6b246bd8c] : List (Rule (edge c2737c131aef2ca3e))).get 22 0 11 (by decide) (by decide)

theorem c70c604309a5d4515 : Universal (edge cbf708d3be68e10f9) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbf708d3be68e10f9))).get ([c0f8f23bd831a3464] : List (PortOrder.Rule (edge cbf708d3be68e10f9))).get 28 14 (by decide) (by decide) (by decide)

theorem c44a3d148f51983e6 : Universal (edge c458a92dd1a28a6fa) 13 :=
  LeafCertificates.relabel c458a92dd1a28a6fa cb183037b701d486f ([3, 1, 2, 0, 8, 9, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @cb8e8a5dbc017b9da) (by decide)

noncomputable def cb568d3f4ae0ee0d6 : PortOrder.Rule (edge c463026ed5cb0cb0d) :=
  PortOrder.labelled c463026ed5cb0cb0d (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c22739b4008912081 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c22739b4008912081 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c24a1d48cabfd8541) (by exact @c7227043c9b76d235))
    c4acb8be8b604bcf8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c463026ed5cb0cb0d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c22739b4008912081 c506505ea77394bb5) p)) (c4acb8be8b604bcf8 e.1) (c4acb8be8b604bcf8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce01acc9ffbfedaa4 : PortOrder.Rule (edge ca3b6859947047d70) :=
  PortOrder.labelled ca3b6859947047d70 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c28eb56830310a847 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c28eb56830310a847 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cc7049c04182ed851) (by exact @c7227043c9b76d235))
    c710eda5fca966be7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca3b6859947047d70.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c28eb56830310a847 c506505ea77394bb5) p)) (c710eda5fca966be7 e.1) (c710eda5fca966be7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce6c044ad092c44e2 : PortOrder.Rule (edge cb0155da1bc6b8b53) :=
  PortOrder.labelled cb0155da1bc6b8b53 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ce9cde203b906fb2f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 ce9cde203b906fb2f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cccba8f63625ba521) (by exact @c7227043c9b76d235))
    c72a58bc9d7885aad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb0155da1bc6b8b53.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ce9cde203b906fb2f c506505ea77394bb5) p)) (c72a58bc9d7885aad e.1) (c72a58bc9d7885aad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c40bb0a977ae74a7e : PortOrder.Rule (edge cafdbc4a3f3bebe1f) :=
  PortOrder.labelled cafdbc4a3f3bebe1f (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 18 17 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c3dcd9d52863ecee5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c3dcd9d52863ecee5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c52c66e74f332db1d) (by exact @c7227043c9b76d235))
    c38a721ad22694455 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cafdbc4a3f3bebe1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c3dcd9d52863ecee5 c506505ea77394bb5) p)) (c38a721ad22694455 e.1) (c38a721ad22694455 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3a79bdf59e72684d : Universal (edge c64498b3345987135) 20 :=
  by_window ([cfd9de5de6e8c685f] : List (Rule (edge c64498b3345987135))).get 20 0 10 (by decide) (by decide)

def c15c3be8a907b1bbd : Rule (edge c66783f5f4c42eef8) :=
  labelled_rule c66783f5f4c42eef8 c506505ea77394bb5 c5016d9d1c24c3881 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cd7542fe39f502dfe) (by decide) (by decide)

def c80399cbca5e3d5a4 : Rule (edge cf15e88f92b5519f3) :=
  labelled_rule cf15e88f92b5519f3 cc5c4f3b75a40fd5b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cbbd821584f7ba71b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6a7818f28b6d8171 : Universal (edge c9944ac2178b4f847) 14 :=
  LeafCertificates.relabel c9944ac2178b4f847 cf26518c3639bd1ce ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cd0f3440488df2ae7) (by decide)

def c736e3f817ee41b7e : Rule (edge cccfb047d632c51ee) :=
  labelled_rule cccfb047d632c51ee cc3f40175ebd29f0a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c9bea4f138d10603f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c195d07446dd3a1b6 : Rule (edge cd3c6c5558284406d) :=
  labelled_rule cd3c6c5558284406d c061bd7e32224b540 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c3c3c5c77d90f10a2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd23c15360c1bcce5 : Universal (edge c8702f561bd7061e8) 14 :=
  LeafCertificates.relabel c8702f561bd7061e8 c9da46aed31acacb5 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @cb6e7b973e3c01b05) (by decide)

def c1595a0a9b5f7422d : Rule (edge c01d7b5f53cf42ea3) :=
  labelled_rule c01d7b5f53cf42ea3 c5ed3e0b4cdac3674 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c15b18650e1807328) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb19c78224a55983b : Rule (edge c16e70198f1d4e3df) :=
  labelled_rule c16e70198f1d4e3df c805aca1094d9fe75 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c6622efca99a33a84) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdc2323c5b30729c3 : Rule (edge c861afeffebf83278) :=
  labelled_rule c861afeffebf83278 c23c160a343dda29e ce938112f6389feef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @cc5e0bc6dbb533cc0) (by decide) (by decide)

def c30cd26b362fd0284 : Rule (edge c532b3ac500d8b11c) :=
  labelled_rule c532b3ac500d8b11c c610b7f39ce6e06a1 ce938112f6389feef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @cc5e0bc6dbb533cc0) (by decide) (by decide)

def c934ba6c1bd15849c : Rule (edge c59bb507f1df969ef) :=
  labelled_rule c59bb507f1df969ef c8fc51f7eb37c7936 ce938112f6389feef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @cc5e0bc6dbb533cc0) (by decide) (by decide)

def cd4411172ff9419e2 : Rule (edge c0eab5f88fc932349) :=
  labelled_rule c0eab5f88fc932349 c4038fb9b25c265fd cad25b1918ac5e1c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @cbb623a4e99a424d7) (by decide) (by decide)

def c344fe8dbf78c84ac : Rule (edge c9043d86712a37355) :=
  labelled_rule c9043d86712a37355 c23c160a343dda29e cad25b1918ac5e1c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @cbb623a4e99a424d7) (by decide) (by decide)

def c300953d0671d9f01 : Rule (edge ce5221e430569be44) :=
  labelled_rule ce5221e430569be44 c333a878e83ea8d96 cc9885e8f32c658f7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @cfaa7f8cbd8c02e3c) (by decide) (by decide)

theorem c3fda90ba299b9b96 : Universal (edge c4df6ac53fa6cc7c9) 21 :=
  combine_pieces c4df6ac53fa6cc7c9 c5920c1f4104867f2 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c7bcb334011092782) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

theorem ccf785785e876dee8 : Universal (edge c16a21055753ceb88) 22 :=
  by_window ([c1a367e1c6246b03b] : List (Rule (edge c16a21055753ceb88))).get 22 0 11 (by decide) (by decide)

theorem c06936391081e7b9e : Universal (edge ccdce5709991bdf62) 10 :=
  by_window ([c2f09c4989ae8fb6d, c366471992560574f, c0241413d2eb6b7ac] : List (Rule (edge ccdce5709991bdf62))).get 10 4 0 (by decide) (by decide)

def cf7e2390106c4c8b2 : Rule (edge c67dc992681901b70) :=
  labelled_rule c67dc992681901b70 c506505ea77394bb5 cc039215554f3da1e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c9d05902a27b9d54a) (by decide) (by decide)

noncomputable def c264834d15acf9eed : PortOrder.Rule (edge c52ee7b57ae8eba8e) :=
  PortOrder.labelled c52ee7b57ae8eba8e (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c17c38d94fe9eee6b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c17c38d94fe9eee6b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c71f120b9bf2ebcb6) (by exact @c7227043c9b76d235))
    cf150335a12a936fe (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c52ee7b57ae8eba8e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c17c38d94fe9eee6b c506505ea77394bb5) p)) (cf150335a12a936fe e.1) (cf150335a12a936fe e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0ad0dec528be6e6a : PortOrder.Rule (edge c48164e1f77e01188) :=
  PortOrder.labelled c48164e1f77e01188 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cd77e39fa717bffe3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cd77e39fa717bffe3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cc9e0363bf764da37) (by exact @c7227043c9b76d235))
    c4acb8be8b604bcf8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c48164e1f77e01188.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cd77e39fa717bffe3 c506505ea77394bb5) p)) (c4acb8be8b604bcf8 e.1) (c4acb8be8b604bcf8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c876c2bd001eb7586 : PortOrder.Rule (edge ca14ee3741abb9bbe) :=
  PortOrder.labelled ca14ee3741abb9bbe (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c6966b44c42a0f869 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c6966b44c42a0f869 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ca1e1d1ef9d57f825) (by exact @c7227043c9b76d235))
    c710eda5fca966be7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca14ee3741abb9bbe.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c6966b44c42a0f869 c506505ea77394bb5) p)) (c710eda5fca966be7 e.1) (c710eda5fca966be7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdb126644f07432bb : PortOrder.Rule (edge c24903fd0a0ce3502) :=
  PortOrder.labelled c24903fd0a0ce3502 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ce275ac311416c41c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 ce275ac311416c41c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c80ce68d8ad1102f9) (by exact @c7227043c9b76d235))
    c72a58bc9d7885aad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c24903fd0a0ce3502.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ce275ac311416c41c c506505ea77394bb5) p)) (c72a58bc9d7885aad e.1) (c72a58bc9d7885aad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c58d1ab6eb63f7549 : PortOrder.Rule (edge c73dde39a52e1e48f) :=
  PortOrder.labelled c73dde39a52e1e48f (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cdcd966929b1d156f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cdcd966929b1d156f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ca403124ed670a226) (by exact @c7227043c9b76d235))
    c38a721ad22694455 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c73dde39a52e1e48f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cdcd966929b1d156f c506505ea77394bb5) p)) (c38a721ad22694455 e.1) (c38a721ad22694455 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c750e190488a3619d : Universal (edge caded569391a9f18f) 20 :=
  by_window ([ce5c6e4c8932b70cb] : List (Rule (edge caded569391a9f18f))).get 20 0 10 (by decide) (by decide)

theorem c5f229650bc697928 : Universal (edge cfbdb7fa1f183c64b) 17 :=
  combine_pieces cfbdb7fa1f183c64b c219548f665b0264b c575ec6dce026652c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @c87f355a3fb1d1188) (by exact @c11d2cffe2bf4a2e5) (by decide) (by decide)

theorem c9d77f0dc284c3d17 : Universal (edge c889979f29fc7dd9c) 18 :=
  combine_pieces c889979f29fc7dd9c c219548f665b0264b cdba7397a7d24a148 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 13 (by exact @c87f355a3fb1d1188) (by exact @c4712896f47c2a2a9) (by decide) (by decide)

def ccdbbbea3f94803da : Rule (edge cb45fb0fb688a35ec) :=
  labelled_rule cb45fb0fb688a35ec c5381c1ef23dcc5e3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c9079b820e058d0fc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccdff21c3afe97d30 : Rule (edge c1c24468e30af2c44) :=
  labelled_rule c1c24468e30af2c44 c12b8f70c37f1dff3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @ce704ec6180c9334f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5751455906786c18 : Rule (edge cf782371f2e825ba7) :=
  labelled_rule cf782371f2e825ba7 cc41115d31640a09c ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 3 (by exact @c531d89ddfd732936) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c626dfb24a4ae8021 : Rule (edge ccbbd32d2a5d90fcf) :=
  labelled_rule ccbbd32d2a5d90fcf c333a878e83ea8d96 caac5b5cfd239f78f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c64de1d882c8d1b60) (by decide) (by decide)

theorem cbf55231a2fda49b4 : Universal (edge c6993d92638df356b) 18 :=
  combine_pieces c6993d92638df356b c219548f665b0264b cbbb4c77f648f2890 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 13 (by exact @c87f355a3fb1d1188) (by exact @c8d940268151d5a0c) (by decide) (by decide)

def c3197ac6c307c8f03 : Rule (edge ce8c7a1046f98bcad) :=
  labelled_rule ce8c7a1046f98bcad c4038fb9b25c265fd caac5b5cfd239f78f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c64de1d882c8d1b60) (by decide) (by decide)

def ca1205b9b657caf1a : Rule (edge c3ffe6394796d2385) :=
  labelled_rule c3ffe6394796d2385 cc1e6b3bd7034d066 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c391fb966ddf69394) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c65169524593fc5db : Rule (edge cc92e3d985dd32e99) :=
  labelled_rule cc92e3d985dd32e99 c23c160a343dda29e caac5b5cfd239f78f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c64de1d882c8d1b60) (by decide) (by decide)

def c3f592c05334cd197 : Rule (edge c1ace6c38828a08b6) :=
  labelled_rule c1ace6c38828a08b6 c04864ccdc94163c5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cbeb96ccf89fee6fa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4dfa500217c2268d : Rule (edge caa81311501bf72ae) :=
  labelled_rule caa81311501bf72ae c610b7f39ce6e06a1 caac5b5cfd239f78f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c64de1d882c8d1b60) (by decide) (by decide)

theorem c0f0674cc39f1bfd9 : Universal (edge c71bb0f31419789bf) 18 :=
  by_window ([c4039fd3b9d20addd, cd3518a632619cdef] : List (Rule (edge c71bb0f31419789bf))).get 18 6 3 (by decide) (by decide)

def ced5a5b63cc10b7bc : Rule (edge c853363fb582b2a90) :=
  labelled_rule c853363fb582b2a90 c8fc51f7eb37c7936 caac5b5cfd239f78f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c64de1d882c8d1b60) (by decide) (by decide)

def cb6a865e139f1a1f6 : Rule (edge c70d2a206a253cfc2) :=
  labelled_rule c70d2a206a253cfc2 c333a878e83ea8d96 c9b12838e339d483c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c1544c70a784b0a1f) (by decide) (by decide)

theorem c3348779a20c5d4ed : Universal (edge cd1287c7d2e9797b5) 19 :=
  combine_pieces cd1287c7d2e9797b5 c93b14bb413803bef cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @ca8cc91cba6c44042) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

def c4b5d74802dbe9d53 : Rule (edge c7643cd2978628243) :=
  labelled_rule c7643cd2978628243 c4038fb9b25c265fd c9b12838e339d483c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c1544c70a784b0a1f) (by decide) (by decide)

theorem c9ee43b87f46bed66 : Universal (edge c363d3a53e90a7f1a) 17 :=
  by_window ([cc27398365d685ae5, cdf1f7a55fadc2c9a] : List (Rule (edge c363d3a53e90a7f1a))).get 17 4 3 (by decide) (by decide)

def cb574e5aa20c063a1 : Rule (edge c2a6a3971531a23fd) :=
  labelled_rule c2a6a3971531a23fd c23c160a343dda29e c9b12838e339d483c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c1544c70a784b0a1f) (by decide) (by decide)

theorem c4a2e864c91704943 : Universal (edge cb85db8d84d7b0900) 19 :=
  by_window ([caf041c9a8e47593c, c6002d3d27ae9661f] : List (Rule (edge cb85db8d84d7b0900))).get 19 5 3 (by decide) (by decide)

theorem cc68e19d246a33a4a : Universal (edge c70d5e1dc87ba4e89) 20 :=
  combine_pieces c70d5e1dc87ba4e89 c5920c1f4104867f2 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c7bcb334011092782) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

def c8e95ca275a863b25 : Rule (edge ca091c4ae3dfecaae) :=
  labelled_rule ca091c4ae3dfecaae c333a878e83ea8d96 c2cc37e5bd6b42d3c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cc3575a8278c7c9d9) (by decide) (by decide)

theorem c6a9f0cfe65ca0d98 : Universal (edge c473b01104bfae3f2) 13 :=
  ScoreSeed.by_scores ([c50d52cc2fc2894db, c9e14b7694bc54d64, ce5b889dd7d1db28a, c4d0d072860a5416f] : List (Rule (edge c473b01104bfae3f2))).get 13 6 6 (by decide) cf5ee67fd0f647724

def c0f945ca8013a2fcb : Rule (edge c249617d152dc9935) :=
  labelled_rule c249617d152dc9935 c506505ea77394bb5 c142353065f7ccea2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cfb2e58a83e476b6d) (by decide) (by decide)

def c61557c9348e97fb0 : Rule (edge c0ecd0c755edcd326) :=
  labelled_rule c0ecd0c755edcd326 c55c672d5cb4fd066 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c3f3b80f71d6fee76) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdb626d41bc0cdceb : Universal (edge c8aec74421afabc8f) 14 :=
  by_window ([c8d31b8a7b41b6e6e, c1e6e004c2b43f255] : List (Rule (edge c8aec74421afabc8f))).get 14 0 7 (by decide) (by decide)

def c08976d6795f3b7c9 : Rule (edge c878e72e47dd4791a) :=
  labelled_rule c878e72e47dd4791a c506505ea77394bb5 c2c28c1864e1f404d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c34d20d2c5e3fb70a) (by decide) (by decide)

noncomputable def c647b0bf806771094 : PortOrder.Rule (edge c1aca5d5aabaf93e1) :=
  PortOrder.labelled c1aca5d5aabaf93e1 (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @ca5ecd6471b12721d) (by exact @c7227043c9b76d235))
    ca4f314ad7a07f2b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1aca5d5aabaf93e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5) p)) (ca4f314ad7a07f2b7 e.1) (ca4f314ad7a07f2b7 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cfb5ebf707d589c9d : Rule (edge c73cb432143519c55) :=
  labelled_rule c73cb432143519c55 c506505ea77394bb5 cab49af02864f4faf ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cbb86daa192804ccd) (by decide) (by decide)

def ca7e5ad23b1f0b519 : Rule (edge c1d17bcc8cc3e589c) :=
  labelled_rule c1d17bcc8cc3e589c c506505ea77394bb5 c7e8d89082abce7f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cd553ba1c4fac269c) (by decide) (by decide)

theorem c3621537d5ebd28f3 : Universal (edge cfc1afea475e16d81) 17 :=
  combine_pieces cfc1afea475e16d81 cdc11cbfe32f5d516 c95a32a9694627dfb ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @cfad4b4f154018f3f) (by exact @cac0b54d3f20160f2) (by decide) (by decide)

noncomputable def c5051a3cd7324d24d : PortOrder.Rule (edge cad7f44327f132de0) :=
  PortOrder.labelled cad7f44327f132de0 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c5dae3387ad8c0244) (by exact @c7227043c9b76d235))
    c9c1416dccfeb43cd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cad7f44327f132de0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5) p)) (c9c1416dccfeb43cd e.1) (c9c1416dccfeb43cd e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf4386d9bed963da5 : PortOrder.Rule (edge c910a152a2ea8c800) :=
  PortOrder.labelled c910a152a2ea8c800 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca801b8869943eb31 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 ca801b8869943eb31 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @ce04871c88e2ea028) (by exact @c7227043c9b76d235))
    c288581935db1d1ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c910a152a2ea8c800.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca801b8869943eb31 c506505ea77394bb5) p)) (c288581935db1d1ff e.1) (c288581935db1d1ff e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c007c88d3fddcfab2 : PortOrder.Rule (edge c9e43037b593537ca) :=
  PortOrder.labelled c9e43037b593537ca (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c8847455b4816f51b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c8847455b4816f51b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @cb413944b34103a4f) (by exact @c7227043c9b76d235))
    c6767970fe5731ad8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e43037b593537ca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c8847455b4816f51b c506505ea77394bb5) p)) (c6767970fe5731ad8 e.1) (c6767970fe5731ad8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c58f445c86d7a2c60 : Rule (edge c527f608a0d684ac2) :=
  labelled_rule c527f608a0d684ac2 c333a878e83ea8d96 ceffb5f764ef9e56f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c45cc1cbc7225561e) (by decide) (by decide)

noncomputable def cb83815bff4a087d6 : PortOrder.Rule (edge c41c801a7ed9ff620) :=
  PortOrder.labelled c41c801a7ed9ff620 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c0997886808ad09a6) (by exact @c7227043c9b76d235))
    c9c1416dccfeb43cd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41c801a7ed9ff620.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5) p)) (c9c1416dccfeb43cd e.1) (c9c1416dccfeb43cd e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

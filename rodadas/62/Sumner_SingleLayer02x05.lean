import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def cb832ed7428c4ceab : Rule (edge c20f0100bc684f287) :=
  labelled_rule c20f0100bc684f287 c4781a4657d72e7b6 c523662e5dee26b74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c22cda4746035acc1) (by decide) (by decide)

def c32cecc1067f37005 : Rule (edge c5b75f3d84a4dda32) :=
  labelled_rule c5b75f3d84a4dda32 c318e866e782d32cc c523662e5dee26b74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @cdc2b1b079392c4a9) (by exact @c22cda4746035acc1) (by decide) (by decide)

def cafdfb85d650e8e4d : Rule (edge c6c3b824042f3e7ea) :=
  labelled_rule c6c3b824042f3e7ea c333a878e83ea8d96 c55b83511c0aee3b5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c0eb5124786342df1) (by decide) (by decide)

noncomputable def c35993d937270bd83 : PortOrder.Rule (edge ca1e80512c196b767) :=
  PortOrder.labelled ca1e80512c196b767 (PortOrder.four 3 2 9 0) (PortOrder.four 3 2 11 0) (PortOrder.four 14 2 13 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c4d129593a5fb7556) (by exact @c7227043c9b76d235))
    c4fc135b1d38ff306 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca1e80512c196b767.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5) p)) (c4fc135b1d38ff306 e.1) (c4fc135b1d38ff306 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf161be623ed705e0 : PortOrder.Rule (edge ca1e80512c196b767) :=
  PortOrder.labelled ca1e80512c196b767 (PortOrder.four 3 2 9 0) (PortOrder.four 3 2 11 0) (PortOrder.four 12 14 11 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c4d129593a5fb7556) (by exact @c7227043c9b76d235))
    c4fc135b1d38ff306 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca1e80512c196b767.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cdaaa5515b6fd3c49 c506505ea77394bb5) p)) (c4fc135b1d38ff306 e.1) (c4fc135b1d38ff306 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c141f36dc3a7be4ae : PortOrder.Middle (edge c5ec9831870832692) 27 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5ec9831870832692) ce2547fae6edf3c72 27 11 16 {0}
    [(1,0,false,0), (10,0,false,0), (2,1,true,0), (6,1,true,0), (11,10,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (15,6,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5ec9831870832692) (edge c4781a4657d72e7b6) ce2547fae6edf3c72 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c06882ba0520fa6e3 : PortOrder.Middle (edge c8ab329efb41824e4) 24 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8ab329efb41824e4) c2a55627470107a28 24 11 14 {0}
    [(11,0,true,0), (1,0,false,0), (9,0,false,0), (2,1,true,0), (5,1,true,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (14,5,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8ab329efb41824e4) (edge c4781a4657d72e7b6) c2a55627470107a28 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6fcd902d37153e85 : Universal (edge c05693f6f4d8cdfbe) 15 :=
  combine_pieces c05693f6f4d8cdfbe c7f26bb9220e70106 ce5b88a110408b447 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @c70071f07b7158a19) (by decide) (by decide)

theorem c6b2eccb214522305 : Universal (edge c0c9871192e4ba092) 13 :=
  combine_pieces c0c9871192e4ba092 cdb5763844f0adf54 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    13 2 (by exact @cf78c547291a6a587) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem caf1a0502c47e7c72 : Universal (edge c560d81cb2a900d06) 11 :=
  combine_pieces c560d81cb2a900d06 c80fb925ce0c40873 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    11 2 (by exact @c957e1869d573fa25) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

noncomputable def c107b7dbf3f3848dd : PortOrder.Rule (edge cee6b8c61184a0da1) :=
  PortOrder.labelled cee6b8c61184a0da1 (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 13 0) (PortOrder.four 13 15 13 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c078c9b6ec9e496e7) (by exact @c7227043c9b76d235))
    c071adf2c0fa7fbe3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cee6b8c61184a0da1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5) p)) (c071adf2c0fa7fbe3 e.1) (c071adf2c0fa7fbe3 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7050e509b8eae755 : PortOrder.Rule (edge cee6b8c61184a0da1) :=
  PortOrder.labelled cee6b8c61184a0da1 (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 13 0) (PortOrder.four 15 12 13 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c078c9b6ec9e496e7) (by exact @c7227043c9b76d235))
    c071adf2c0fa7fbe3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cee6b8c61184a0da1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 cd939cccdd634f5d8 c506505ea77394bb5) p)) (c071adf2c0fa7fbe3 e.1) (c071adf2c0fa7fbe3 e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c6c78a358c5793cab : Rule (edge c99004f9348fd168a) :=
  labelled_rule c99004f9348fd168a c23c160a343dda29e c806bbdfebdc6313a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @cc859647e381ec0e8) (by decide) (by decide)

def cc896dcfa81eca5ac : Rule (edge c4de90a82d80b9d72) :=
  labelled_rule c4de90a82d80b9d72 c23c160a343dda29e c523662e5dee26b74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c22cda4746035acc1) (by decide) (by decide)

theorem c823b945f0aa15c68 : PortOrder.Middle (edge c16d2c70af4a12bcb) 29 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c16d2c70af4a12bcb) c280c6de240270da1 29 12 17 {0}
    [(1,0,false,0), (10,0,false,0), (2,1,true,0), (6,1,true,0), (11,10,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (15,6,true,0), (16,6,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c16d2c70af4a12bcb) (edge c4781a4657d72e7b6) c280c6de240270da1 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2dd169b53bb0791c : PortOrder.Middle (edge ca3e49a30fe8473a7) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca3e49a30fe8473a7) ce2547fae6edf3c72 26 12 15 {0}
    [(11,0,true,0), (1,0,false,0), (9,0,false,0), (2,1,true,0), (5,1,true,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (14,5,true,0), (15,5,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca3e49a30fe8473a7) (edge c4781a4657d72e7b6) ce2547fae6edf3c72 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfebf9c5dc83bfeaa : Universal (edge c6336907414c08f95) 16 :=
  combine_pieces c6336907414c08f95 c7517c4eb6b9365ab ce5b88a110408b447 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @c70071f07b7158a19) (by decide) (by decide)

def c30886ee91834bbc3 : Rule (edge ca8f603db5adbf04d) :=
  labelled_rule ca8f603db5adbf04d c23c160a343dda29e c61f31a5f5485ed9c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c1a27781e1ad171b1) (by decide) (by decide)

def cc21091141f1b8204 : Rule (edge c763d69b6f3ddaec2) :=
  labelled_rule c763d69b6f3ddaec2 c23c160a343dda29e c2397c2725017024f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @cef808e88b995ef0e) (by decide) (by decide)

def c470693dfe44d1c80 : Rule (edge c62df69978d9a2812) :=
  labelled_rule c62df69978d9a2812 c23c160a343dda29e c304279efffee451a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c1c9ff28679bb936c) (by decide) (by decide)

theorem cc0c4b8f16642d6ff : Universal (edge c684460b28ce90a52) 12 :=
  combine_pieces c684460b28ce90a52 c8441b223f2a7b498 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    12 2 (by exact @c81aecfe3c6b78b14) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def ca8f6afcaaf8e8dc3 : Rule (edge cce166bf101165298) :=
  labelled_rule cce166bf101165298 c333a878e83ea8d96 c3a958a1d8c0404df ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c9d7a4cc2e55ce86e) (by decide) (by decide)

theorem c9ea9b6d90dd46bc4 : Universal (edge c4f20d97e2446ac26) 14 :=
  combine_pieces c4f20d97e2446ac26 c7517c4eb6b9365ab c7f26bb9220e70106 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @ccc703347109a2ab0) (by decide) (by decide)

theorem c16142a49ce117951 : Universal (edge cede459520b1857c4) 18 :=
  combine_pieces cede459520b1857c4 c7f26bb9220e70106 c7448d3f458a11a49 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ccc703347109a2ab0) (by exact @c23eddd0bb74fe24c) (by decide) (by decide)

theorem cadd04d3514d8ed01 : Universal (edge c576a89f98bc71797) 17 :=
  combine_pieces c576a89f98bc71797 c60e7fa1cbd4814df c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10]).get
    17 2 (by exact @c29c33d73b0b18a50) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem ca68294af4062cd45 : PortOrder.Middle (edge ca8247a09ef3a801e) 27 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca8247a09ef3a801e) c183f380e9a36411d 27 10 14 {6}
    [(1,6,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (0,1,false,0), (2,1,false,0), (10,0,true,0), (12,0,false,0), (13,0,false,0), (3,2,false,0), (11,10,true,0), (4,2,false,0), (5,2,false,0), (14,0,false,0), (15,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca8247a09ef3a801e) (edge c4781a4657d72e7b6) c183f380e9a36411d {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c225a6d0f4799bb8a : Universal (edge c1266cf2e5c8a17ae) 17 :=
  combine_pieces c1266cf2e5c8a17ae cab549db1a7b68f25 c5d4412ab1d1a0783 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 8]).get
    8 11 (by exact @c8e194784b2c544c4) (by exact @c03a809ba92206cef) (by decide) (by decide)

theorem cfa9568e3cb577831 : PortOrder.Middle (edge c4dc6f74d59841595) 24 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4dc6f74d59841595) c5f697e3cbf2f31e9 24 9 12 {5}
    [(1,5,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0), (0,1,false,0), (2,1,false,0), (9,0,true,0), (11,0,false,0), (12,0,false,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (13,0,false,0), (14,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4dc6f74d59841595) (edge c4781a4657d72e7b6) c5f697e3cbf2f31e9 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c80ae736ded0f9ff7 : Universal (edge c8f47257a584ed41a) 15 :=
  combine_pieces c8f47257a584ed41a cab549db1a7b68f25 cbad09840637137ff ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 7]).get
    8 9 (by exact @c8e194784b2c544c4) (by exact @c20f072aefff6bc09) (by decide) (by decide)

theorem ce9595e664c98dbac : Universal (edge cb4bc91e001cfeb8e) 13 :=
  combine_pieces cb4bc91e001cfeb8e cd1a0f86ed5f0560b c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    13 2 (by exact @c720b354d61daf5f9) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem cbe49ce8e20010bb6 : PortOrder.Middle (edge cdcf44ea277c4b13e) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdcf44ea277c4b13e) c37c5bc3d7b05cba0 21 8 10 {4}
    [(1,4,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (0,1,false,0), (2,1,false,0), (8,0,true,0), (10,0,false,0), (9,8,true,0), (11,0,false,0), (3,2,false,0), (12,0,false,0), (13,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdcf44ea277c4b13e) (edge c4781a4657d72e7b6) c37c5bc3d7b05cba0 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c979ff16ff13c2c3b : Universal (edge cfc76597a9f02c73e) 13 :=
  combine_pieces cfc76597a9f02c73e cab549db1a7b68f25 c2e34c05e1c7db920 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 6]).get
    8 7 (by exact @c8e194784b2c544c4) (by exact @c8e3f9dbe53076800) (by decide) (by decide)

def c7071a8fe0405cba9 : Rule (edge cdcf44ea277c4b13e) :=
  labelled_rule cdcf44ea277c4b13e c333a878e83ea8d96 c66fcddc15a3e0981 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c32d49731d8716b85) (by decide) (by decide)

theorem ce254fc5a62802674 : Universal (edge c6fb2d317f797b4e9) 9 :=
  combine_pieces c6fb2d317f797b4e9 cd868ddc4a366857a c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @ccf58e8743b00d386) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def ce1dfef0eb3dd9374 : Rule (edge cdde744e918143bc0) :=
  labelled_rule cdde744e918143bc0 c333a878e83ea8d96 c1e1084dba1d545f0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c7d0f188aa93e0881) (by decide) (by decide)

def c16e28adfb34da5c4 : Rule (edge ca637e4ebf1ace347) :=
  labelled_rule ca637e4ebf1ace347 c333a878e83ea8d96 cad9c1d8474a3f6ce ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @cdbbbea2889153a86) (by decide) (by decide)

def cd14ac4c5cbbf5b92 : Rule (edge ca637e4ebf1ace347) :=
  labelled_rule ca637e4ebf1ace347 c4781a4657d72e7b6 c66cbb88b48d6b869 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c143bdb7e0e4a0d64) (by decide) (by decide)

def c012b2d62fd3e198e : Rule (edge cdde744e918143bc0) :=
  labelled_rule cdde744e918143bc0 c318e866e782d32cc c66cbb88b48d6b869 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @cdc2b1b079392c4a9) (by exact @c143bdb7e0e4a0d64) (by decide) (by decide)

theorem c080b043d28f046c6 : Universal (edge c6e8308fb61695a06) 8 :=
  combine_pieces c6e8308fb61695a06 c6603ce203cbb9544 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5]).get
    7 2 (by exact @cc55475566ea47a27) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def c9d5528df45cec0a8 : Rule (edge cc4fa8f2c15883cef) :=
  labelled_rule cc4fa8f2c15883cef c333a878e83ea8d96 c162442da14287f29 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c86d50ce55a59c604) (by decide) (by decide)

theorem ccf8c70eff5867616 : PortOrder.Middle (edge c391a5b192929bbee) 11 2 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c391a5b192929bbee) c102b1e4c651f32fa 11 2 7 {0}
    [(1,0,false,0), (2,1,true,0), (3,0,false,0), (4,3,false,0), (5,0,true,0), (6,0,true,0), (7,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c391a5b192929bbee) (edge c4781a4657d72e7b6) c102b1e4c651f32fa {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb1395a4ce85877f7 : Rule (edge c4fa2a0c1e317517c) :=
  labelled_rule c4fa2a0c1e317517c cd3b9aaac873c5816 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @cca4d4618c37bddc1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c362a0f8869bf0264 : Rule (edge c4fa2a0c1e317517c) :=
  labelled_rule c4fa2a0c1e317517c c506505ea77394bb5 c523662e5dee26b74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c22cda4746035acc1) (by decide) (by decide)

noncomputable def cc2f73feb845a6849 : PortOrder.Rule (edge c9df8a8c6a7ac6fcf) :=
  PortOrder.labelled c9df8a8c6a7ac6fcf (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 12 0) (PortOrder.four 15 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c63191a234ad7eef8) (by exact @c7227043c9b76d235))
    c071adf2c0fa7fbe3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9df8a8c6a7ac6fcf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5) p)) (c071adf2c0fa7fbe3 e.1) (c071adf2c0fa7fbe3 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccbd28c2330109b6d : PortOrder.Rule (edge c9df8a8c6a7ac6fcf) :=
  PortOrder.labelled c9df8a8c6a7ac6fcf (PortOrder.four 3 2 10 0) (PortOrder.four 3 2 12 0) (PortOrder.four 13 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cb9ea8b28f7e03af2) (by exact @c63191a234ad7eef8) (by exact @c7227043c9b76d235))
    c071adf2c0fa7fbe3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9df8a8c6a7ac6fcf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c1fbf6d32ad0cb882 c268202362847b14e c506505ea77394bb5) p)) (c071adf2c0fa7fbe3 e.1) (c071adf2c0fa7fbe3 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s52cap (r t : ℕ) : s52cost r t≤0 := by
  have core : s52coreCost t≤0 := by unfold s52coreCost; omega
  by_cases enough : 3≤r+2*t+0
  · have fallback : max (s52coreCost t) (3-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s52cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem c1d7a3cab64f1386d : Universal (edge c2ef93980238bbda2) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c2ef93980238bbda2) 24 _ R ht size
  intro U _ R ht size
  exact c8c4caf4a32fb9d7a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c7cb2c65696164a4e : Universal (edge c46777cd2db064270) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c46777cd2db064270) 26 _ R ht size
  intro U _ R ht size
  exact cae0403a7484ff7d1.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def cd9130b684de436e7 : Rule (edge c8d0a01e8901744be) :=
  labelled_rule c8d0a01e8901744be c89571b5e53d10df5 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12]).get
    14 1 (by exact @c8c60306f864c871f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c30a5bb27f10b233e : Universal (edge c7df4d6b4afaf023e) 9 :=
  combine_pieces c7df4d6b4afaf023e cae44a7f27cdab4cf c787104f1e021caa1 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2, .inr 3]).get
    8 4 (by exact @ca6fc69eb2a5240a9) (by exact @c37811534caf2bf82) (by decide) (by decide)

theorem c8f6ddb3eafa67fea : Universal (edge c273341a000c34091) 10 :=
  combine_pieces c273341a000c34091 cc0d9b3a5b28e95c6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @c0ddc5c0da0287c1c) (by exact @c23283b870e88006f) (by decide) (by decide)

def c7c9fbfbab9addbdc : Rule (edge cd7eb62a104976b7b) :=
  labelled_rule cd7eb62a104976b7b c888e7f4d822f31ed c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @c87e05857e56daa65) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c498d099da9fce307 : PortOrder.Middle (edge cff12728bfa6cff1c) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff12728bfa6cff1c) c0b93d3bb2065d7fd 20 9 11 {0}
    [(1,0,true,0), (9,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (10,0,true,0), (11,0,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff12728bfa6cff1c) (edge c4781a4657d72e7b6) c0b93d3bb2065d7fd {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cfbed371c3df852e4 : Rule (edge cff12728bfa6cff1c) :=
  labelled_rule cff12728bfa6cff1c c0ed6ac4bee3ca576 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @c703a72c761791d45) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cdc6eee0ee5b9ce1e : Universal (edge cec2802fecedeab8b) 12 :=
  combine_pieces cec2802fecedeab8b c84f928baf91926c5 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @c04e04f4b24871074) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c43c32278eebb2153 : Universal (edge c8f00ea5235177ab8) 13 :=
  LeafCertificates.relabel c8f00ea5235177ab8 cd939cccdd634f5d8 ([1, 0, 2, 3, 4, 6, 5, 7, 8, 9]).get false (by decide) (by decide) (by exact @c078c9b6ec9e496e7) (by decide)

theorem c76665c6f91d78e9c : PortOrder.Middle (edge c6ffa42808b5665d2) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6ffa42808b5665d2) c4da69dc0e6eea3ab 22 9 11 {0}
    [(1,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (12,0,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6ffa42808b5665d2) (edge c4781a4657d72e7b6) c4da69dc0e6eea3ab {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem caa0dd653447ace87 : Universal (edge c12d64ad57e02a873) 12 :=
  combine_pieces c12d64ad57e02a873 c0c9d09af820696ce c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @cfd84f1cb8266e4de) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c648217c8c894cd35 : Rule (edge c6ffa42808b5665d2) :=
  labelled_rule c6ffa42808b5665d2 c628d12a9047e0489 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 1 (by exact @c7248983c638f1e0b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c064c8d0516eb3683 : Universal (edge cc4363236ee334645) 14 :=
  combine_pieces cc4363236ee334645 c69428e767b90def1 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @c15c1cc04a09d97e9) (by exact @c23283b870e88006f) (by decide) (by decide)

def c30cd2d62d82ace11 : Rule (edge caa5fd2dedb2c44a1) :=
  labelled_rule caa5fd2dedb2c44a1 ccf3577da18075be2 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 1 (by exact @c2505fb58881d5649) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5badb4d33bb46234 : PortOrder.Middle (edge cdb6889cc19284093) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdb6889cc19284093) c1b73ed734be50cd4 24 10 12 {0}
    [(1,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (13,0,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdb6889cc19284093) (edge c4781a4657d72e7b6) c1b73ed734be50cd4 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfe0fcbdec3939bab : Universal (edge ceabb7c93d9fd95b7) 13 :=
  combine_pieces ceabb7c93d9fd95b7 c0c9d09af820696ce c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    12 5 (by exact @cfd84f1cb8266e4de) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c35170d3edcb98111 : Universal (edge cc2e121320a86076b) 14 :=
  combine_pieces cc2e121320a86076b c21d6b4b6e2e72874 c5eafef575eb37fe3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c96a43e456a0e89a4) (by exact @c5dd9063322d1e8f8) (by decide) (by decide)

theorem c965b484d6bd3a7c8 : PortOrder.Middle (edge c13a9bfce9348d075) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c13a9bfce9348d075) ce3f601cce384d579 16 6 8 {0}
    [(1,0,true,0), (5,0,true,0), (6,0,true,0), (7,0,true,0), (8,0,true,0), (2,1,false,0), (3,1,false,0), (9,0,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c13a9bfce9348d075) (edge c4781a4657d72e7b6) ce3f601cce384d579 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce3beccaafbb112b2 : Rule (edge c13a9bfce9348d075) :=
  labelled_rule c13a9bfce9348d075 c506505ea77394bb5 cc3fc15cd954d7016 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @ce67ab83a77798b68) (by decide) (by decide)

def c8d130025a7838ce3 : Rule (edge c13a9bfce9348d075) :=
  labelled_rule c13a9bfce9348d075 cc0f5ba8c3a4e488d c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @ce4b1243f942ade9a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c0f69776439387c08 : Rule (edge c13a9bfce9348d075) :=
  labelled_rule c13a9bfce9348d075 c69428e767b90def1 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @c15c1cc04a09d97e9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2f7a481890237e1e : Rule (edge cbb639d10830e1f25) :=
  labelled_rule cbb639d10830e1f25 c0089747bc4d409e8 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 1 (by exact @c2de9b535149c44a0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf14e14710d7dea3d : PortOrder.Middle (edge c8c52595e9c321288) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8c52595e9c321288) c0c5c80cd4b6cbfa5 26 11 13 {0}
    [(1,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (14,0,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8c52595e9c321288) (edge c4781a4657d72e7b6) c0c5c80cd4b6cbfa5 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c652d2fba94c2d031 : Universal (edge c330447c2a64932bd) 14 :=
  combine_pieces c330447c2a64932bd c0c9d09af820696ce c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 6 (by exact @cfd84f1cb8266e4de) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem cbd1134ab34ca7141 : Universal (edge cf12453b022e42f08) 15 :=
  combine_pieces cf12453b022e42f08 c66fe8c4eedcf99b7 c5eafef575eb37fe3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @c05e2d8f6662d9e7a) (by exact @c5dd9063322d1e8f8) (by decide) (by decide)

def cb968e93f38d855fd : Rule (edge cf29c9f504ccaac2f) :=
  labelled_rule cf29c9f504ccaac2f c506505ea77394bb5 c822d18f267911454 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c117a12f5bc178a8d) (by decide) (by decide)

def c0bf71a7c4c55abde : Rule (edge cf29c9f504ccaac2f) :=
  labelled_rule cf29c9f504ccaac2f cb4b753e31c30f8db c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @caa0eeda801ecf82b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

noncomputable def c3ede566ebe9e550a : PortOrder.Rule (edge cf29c9f504ccaac2f) :=
  PortOrder.labelled cf29c9f504ccaac2f (PortOrder.four 0 6 2 1) (PortOrder.four 0 6 2 1) (PortOrder.four 0 6 9 7)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cdc2b1b079392c4a9) (by exact @cd06fbaed28e3fe49))
    cbe9515641cd63bcd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf29c9f504ccaac2f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6) p)) (cbe9515641cd63bcd e.1) (cbe9515641cd63bcd e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfa2521ada431cd38 : PortOrder.Rule (edge cf29c9f504ccaac2f) :=
  PortOrder.labelled cf29c9f504ccaac2f (PortOrder.four 0 6 2 1) (PortOrder.four 0 6 2 1) (PortOrder.four 0 6 8 9)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cdc2b1b079392c4a9) (by exact @cd06fbaed28e3fe49))
    cbe9515641cd63bcd (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf29c9f504ccaac2f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c318e866e782d32cc c4781a4657d72e7b6) p)) (cbe9515641cd63bcd e.1) (cbe9515641cd63bcd e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c119113d84a42ebca : Rule (edge c01ec12643db05015) :=
  labelled_rule c01ec12643db05015 c24f493573ea813b4 c4781a4657d72e7b6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 1 (by exact @c1f4992f2ed2d68e0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c9e9b7d7cafc1c546 : PortOrder.Middle (edge c7935458bf4623cad) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7935458bf4623cad) c8827519ce6d61d43 28 12 14 {0}
    [(1,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (2,1,false,0), (3,1,false,0), (4,3,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (15,0,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7935458bf4623cad) (edge c4781a4657d72e7b6) c8827519ce6d61d43 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2b3205541ce9ec13 : Universal (edge c79af0e05aae174ea) 15 :=
  combine_pieces c79af0e05aae174ea c0c9d09af820696ce c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 7 (by exact @cfd84f1cb8266e4de) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c67d4bf097529a0d5 : Universal (edge c7fe7a689e8530146) 16 :=
  combine_pieces c7fe7a689e8530146 c7fad7dbefe3c57fe c5eafef575eb37fe3 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @c4e779bf0a02d3a83) (by exact @c5dd9063322d1e8f8) (by decide) (by decide)

noncomputable def c410a81c8f2aab055 : PortOrder.Rule (edge ce8f428be4f3b7194) :=
  PortOrder.labelled ce8f428be4f3b7194 (PortOrder.four 0 7 2 1) (PortOrder.four 0 7 2 1) (PortOrder.four 0 8 10 1)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cdc2b1b079392c4a9) (by exact @cd06fbaed28e3fe49))
    cbb97c0e41c6b7381 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8f428be4f3b7194.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6) p)) (cbb97c0e41c6b7381 e.1) (cbb97c0e41c6b7381 e.2)))=true by decide) e he))
    [(false,false), (true,true), (false,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def caf714ee957c4f354 : PortOrder.Rule (edge ce8f428be4f3b7194) :=
  PortOrder.labelled ce8f428be4f3b7194 (PortOrder.four 0 7 2 1) (PortOrder.four 0 7 2 1) (PortOrder.four 0 7 9 10)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cdc2b1b079392c4a9) (by exact @cd06fbaed28e3fe49))
    cbb97c0e41c6b7381 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8f428be4f3b7194.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c318e866e782d32cc c4781a4657d72e7b6) p)) (cbb97c0e41c6b7381 e.1) (cbb97c0e41c6b7381 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c953343341bf75290 : PortOrder.Middle (edge c563b7ff8e4b5d719) 29 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c563b7ff8e4b5d719) c089e079d809f460f 29 11 15 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (12,11,true,0), (13,11,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,11,true,0), (4,2,true,0), (5,2,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c563b7ff8e4b5d719) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c38d02b4b0d5a3f61 : Universal (edge c0e9add3f3bfc9209) 16 :=
  combine_pieces c0e9add3f3bfc9209 ce7947ca6cbb01957 cd69ecd9dc9e2eb34 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @c6e65cb480d534c6c) (by exact @cf1f69d5fa6c724c2) (by decide) (by decide)

theorem c37f30430565d53bc : PortOrder.Middle (edge c4bcf9a234612eba6) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4bcf9a234612eba6) cf8893fdf69daad6d 18 7 9 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (6,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (5,2,true,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4bcf9a234612eba6) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cec5a2573b6608891 : Rule (edge c4bcf9a234612eba6) :=
  labelled_rule c4bcf9a234612eba6 c24fcced8f2a8fb0e c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6]).get
    11 3 (by exact @c0b033d90cc63bfc9) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c6afd2788fd9e57d1 : PortOrder.Middle (edge c287ff8e3213c7e59) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c287ff8e3213c7e59) c43ca21eb6b2d4785 19 7 10 {7}
    [(0,7,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c287ff8e3213c7e59) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cac9ab630cc638442 : Rule (edge ca5855d8084026f7a) :=
  labelled_rule ca5855d8084026f7a c4781a4657d72e7b6 cad6cd289e8536748 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @cd06fbaed28e3fe49) (by exact @cda59b0e758e2a759) (by decide) (by decide)

def c834c58a2bd49878e : Rule (edge ca5855d8084026f7a) :=
  labelled_rule ca5855d8084026f7a ca724998f4ebc30ab c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3]).get
    5 3 (by exact @cb438ffa1de7ecb49) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce75f03a0f0c5070f : Rule (edge c287ff8e3213c7e59) :=
  labelled_rule c287ff8e3213c7e59 cf78e8796a35f73e6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7]).get
    12 3 (by exact @c071465f7a8b97d7f) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c69fa6154814be5ca : PortOrder.Middle (edge c00feae606ebc4972) 31 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c00feae606ebc4972) c84ef3f81cfbbd72f 31 11 17 {11}
    [(0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c00feae606ebc4972) (edge c4781a4657d72e7b6) c84ef3f81cfbbd72f {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cadf53e7acc4c9ee3 : PortOrder.Middle (edge c228c78de7af7aa03) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c228c78de7af7aa03) c5bb2f33c17589062 20 9 10 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,6,true,0), (10,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c228c78de7af7aa03) (edge c4781a4657d72e7b6) c5bb2f33c17589062 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6d3fa0ca0624d1ba : Universal (edge c0794800c7de5c65a) 11 :=
  combine_pieces c0794800c7de5c65a c3da958aaa5f0fa52 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @cad0870233059341c) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1dc287c9853a1950 : Rule (edge c228c78de7af7aa03) :=
  labelled_rule c228c78de7af7aa03 c24fcced8f2a8fb0e c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inr (.inl 3)]).get
    11 4 (by exact @c0b033d90cc63bfc9) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cc74cd2117936328d : PortOrder.Middle (edge c72866877618bd2cf) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c72866877618bd2cf) c1e1dc926c54451b2 22 10 12 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (12,7,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c72866877618bd2cf) (edge c4781a4657d72e7b6) c1e1dc926c54451b2 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c819dc290f78ae9b5 : Rule (edge c3a569cde57179448) :=
  labelled_rule c3a569cde57179448 c4781a4657d72e7b6 c27c2c172ca256ddb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @c3acd9d7dd82031f1) (by decide) (by decide)

def c62b70214036ef2be : Rule (edge c3a569cde57179448) :=
  labelled_rule c3a569cde57179448 ca724998f4ebc30ab c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inr (.inl 3)]).get
    5 4 (by exact @cb438ffa1de7ecb49) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c44d49a9ee5189101 : Universal (edge ce56b078a532a2938) 14 :=
  combine_pieces ce56b078a532a2938 c3da958aaa5f0fa52 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @cad0870233059341c) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c360fc330b0775684 : Rule (edge c72866877618bd2cf) :=
  labelled_rule c72866877618bd2cf cf78e8796a35f73e6 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3)]).get
    12 4 (by exact @c071465f7a8b97d7f) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c7b71e5b1ea5cf2bd : PortOrder.Middle (edge cb94930e815de2892) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb94930e815de2892) ce7bceae58d766e46 33 12 18 {11}
    [(0,11,false,0), (12,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,11,true,0), (14,11,true,0), (16,11,true,0), (17,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb94930e815de2892) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c36a7c949942ed094 : Rule (edge cb94930e815de2892) :=
  labelled_rule cb94930e815de2892 c4781a4657d72e7b6 cc13e5929990fdf87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c5d5ae720ef315f00) (by decide) (by decide)

theorem cd94b42a530356369 : PortOrder.Middle (edge c64f92866401bbb21) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c64f92866401bbb21) c2b03dcc29c110532 21 8 10 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,6,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (12,6,false,0), (10,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c64f92866401bbb21) (edge c4781a4657d72e7b6) c2b03dcc29c110532 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8f9fbd9e1129bf84 : Rule (edge cd2a3887364d45a03) :=
  labelled_rule cd2a3887364d45a03 c2a02d15745388150 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @cc4de1baef3cfa3b5) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c324f7a74067fee52 : Rule (edge cd2a3887364d45a03) :=
  labelled_rule cd2a3887364d45a03 c4781a4657d72e7b6 c19633ef098dabc79 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 10 (by exact @cd06fbaed28e3fe49) (by exact @c612683a61cb115b9) (by decide) (by decide)

def ccbb6f639c1182eb1 : Rule (edge c39f70b4a387715e8) :=
  labelled_rule c39f70b4a387715e8 c24fcced8f2a8fb0e c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inr (.inl 3), .inr (.inl 4)]).get
    11 5 (by exact @c0b033d90cc63bfc9) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c01e7e0db52374b46 : PortOrder.Middle (edge c5459211c4ae6056a) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5459211c4ae6056a) cdd99b1aca8d1f7b1 23 9 11 {0}
    [(1,0,false,0), (2,0,false,0), (7,0,false,0), (3,2,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (12,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,7,false,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5459211c4ae6056a) (edge c4781a4657d72e7b6) cdd99b1aca8d1f7b1 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2ef39014bd39f543 : Universal (edge c9698703940da205e) 14 :=
  combine_pieces c9698703940da205e c21d6b4b6e2e72874 c76ad6d134ebb1c3d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c96a43e456a0e89a4) (by exact @c2266dbbf7a676734) (by decide) (by decide)

def c2c4fe16814838d60 : Rule (edge c0b58e5c660970919) :=
  labelled_rule c0b58e5c660970919 cf78e8796a35f73e6 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3), .inr (.inl 4)]).get
    12 5 (by exact @c071465f7a8b97d7f) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def ca88fae91a827f0b9 : Rule (edge c354c4f2ed14040e5) :=
  labelled_rule c354c4f2ed14040e5 ca724998f4ebc30ab c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @cb438ffa1de7ecb49) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c5a1f0c9ca51188ba : Universal (edge c42870833408bdc83) 10 :=
  LeafCertificates.relabel c42870833408bdc83 cc0f5ba8c3a4e488d ([1, 2, 0, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @ce4b1243f942ade9a) (by decide)

theorem c92f926dcffca3bf6 : PortOrder.Middle (edge ccfcda9d011190c14) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccfcda9d011190c14) c5e78268d2efefcd2 35 14 19 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (16,11,true,0), (17,11,true,0), (18,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccfcda9d011190c14) (edge c4781a4657d72e7b6) c5e78268d2efefcd2 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2a97fe84ce71fb70 : Rule (edge ccfcda9d011190c14) :=
  labelled_rule ccfcda9d011190c14 c4781a4657d72e7b6 cc9ada49401b23505 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @c31f64b072166a379) (by decide) (by decide)

def cc46e706db4d7b6cc : Rule (edge c94eff8b939f52fac) :=
  labelled_rule c94eff8b939f52fac c24fcced8f2a8fb0e c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    11 6 (by exact @c0b033d90cc63bfc9) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c342b3c20f566339f : Rule (edge cbb97f09d6edaece1) :=
  labelled_rule cbb97f09d6edaece1 c2a02d15745388150 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @cc4de1baef3cfa3b5) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cc57994728b395938 : Rule (edge cbb97f09d6edaece1) :=
  labelled_rule cbb97f09d6edaece1 c4781a4657d72e7b6 c2839ff007922bd4d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @c2542c5206b5ce57d) (by decide) (by decide)

def c2cca387e80ef3c13 : Rule (edge c39ee5c172d730ca5) :=
  labelled_rule c39ee5c172d730ca5 cf78e8796a35f73e6 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    12 6 (by exact @c071465f7a8b97d7f) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c2aa74f962fdbe1fb : PortOrder.Middle (edge c5668255544da07e8) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5668255544da07e8) ccd2f6eac22fccee3 37 16 20 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,11,true,0), (17,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (18,11,true,0), (19,11,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5668255544da07e8) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2cf4f3c76319a8a6 : Rule (edge c5668255544da07e8) :=
  labelled_rule c5668255544da07e8 c4781a4657d72e7b6 c972f79069150f076 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @cf21aaffb4f0185ec) (by decide) (by decide)

def c071afb9f1b144de6 : Rule (edge c350f9f0b185be5a9) :=
  labelled_rule c350f9f0b185be5a9 c24fcced8f2a8fb0e c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    11 7 (by exact @c0b033d90cc63bfc9) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c6c9115a5ee7760d7 : Rule (edge cc86aa639de38c3e5) :=
  labelled_rule cc86aa639de38c3e5 c2a02d15745388150 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @cc4de1baef3cfa3b5) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c1bc47ba3e16b6bd1 : Rule (edge c19d2a0a0871ed9d2) :=
  labelled_rule c19d2a0a0871ed9d2 cf78e8796a35f73e6 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    12 7 (by exact @c071465f7a8b97d7f) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c5f0a2fcc82899521 : PortOrder.Middle (edge c18463b402d3ecefa) 18 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c18463b402d3ecefa) c1705d379affa8eda 18 7 10 {6}
    [(0,6,false,0), (7,6,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,6,false,0), (10,0,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c18463b402d3ecefa) (edge c4781a4657d72e7b6) c1705d379affa8eda {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c69fc450b4dca04d4 : Universal (edge cf1c3d6e7418b39b5) 11 :=
  combine_pieces cf1c3d6e7418b39b5 cb23d8d914d854495 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c68ac1a825e2fa465) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf385ad3122e86b31 : Universal (edge c60e4edcc13648bb8) 12 :=
  LeafCertificates.relabel c60e4edcc13648bb8 c268202362847b14e ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c63191a234ad7eef8) (by decide)

theorem cafd294d99d5f7181 : PortOrder.Middle (edge cf483a75a5d848bdf) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf483a75a5d848bdf) c88e487b468428362 20 8 11 {7}
    [(0,7,false,0), (8,7,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,7,true,0), (12,7,false,0), (11,0,false,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf483a75a5d848bdf) (edge c4781a4657d72e7b6) c88e487b468428362 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6c0912778b136ca3 : Rule (edge c337972b8296fe208) :=
  labelled_rule c337972b8296fe208 c4781a4657d72e7b6 c8ab4d15edd814e0b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @cbff5e6d05edb766b) (by decide) (by decide)

def c79730dc671a2abee : Rule (edge c337972b8296fe208) :=
  labelled_rule c337972b8296fe208 c624cec23a12aba71 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 3 (by exact @c30cc34a4d855f2f1) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ccd49a7451b139b11 : Universal (edge ce0561e3d0040d816) 14 :=
  combine_pieces ce0561e3d0040d816 cb23d8d914d854495 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @c68ac1a825e2fa465) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c2816dc5e944e1b08 : PortOrder.Middle (edge cc9118d5de831fa60) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc9118d5de831fa60) ce7bceae58d766e46 33 13 18 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (14,11,true,0), (17,11,true,0), (16,11,false,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc9118d5de831fa60) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc9982a951f5e8f16 : Universal (edge c3c0978c043da7e9b) 14 :=
  combine_pieces c3c0978c043da7e9b ce7947ca6cbb01957 cb369f3a5b060e1a2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @c6e65cb480d534c6c) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c0d2937fe34d77df7 : PortOrder.Middle (edge cdfb1e66d78be6697) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdfb1e66d78be6697) cce0cee66269de201 20 9 12 {6}
    [(0,6,false,0), (7,6,true,0), (11,6,false,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,6,true,0), (9,6,true,0), (12,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdfb1e66d78be6697) (edge c4781a4657d72e7b6) cce0cee66269de201 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf34ff5146eb7bd3b : Rule (edge ce8e7674fbea84ef7) :=
  labelled_rule ce8e7674fbea84ef7 c66e819babe5e1973 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inr (.inl 3)]).get
    4 4 (by exact @c2e8bd8e7033ed314) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c8f062597577df501 : Rule (edge ce8e7674fbea84ef7) :=
  labelled_rule ce8e7674fbea84ef7 c4781a4657d72e7b6 c511a5ca6a4649665 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c598919fcb9b399c4) (by decide) (by decide)

theorem c894d1b60714e5660 : PortOrder.Middle (edge cd613adc6254e9e3a) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd613adc6254e9e3a) c269a45ba8691d476 22 10 13 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (12,7,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,0,false,0), (10,7,true,0), (13,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd613adc6254e9e3a) (edge c4781a4657d72e7b6) c269a45ba8691d476 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd53dee8c5ee1ec1e : Rule (edge c628506a83976f350) :=
  labelled_rule c628506a83976f350 c624cec23a12aba71 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inr (.inl 3)]).get
    5 4 (by exact @c30cc34a4d855f2f1) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c51547d3f36570005 : Rule (edge c628506a83976f350) :=
  labelled_rule c628506a83976f350 c4781a4657d72e7b6 c6814805fe360f676 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c3c186fd7a8f174a6) (by decide) (by decide)

theorem c9ebce2bd9a71794d : PortOrder.Middle (edge c9ce51edbc04a662a) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9ce51edbc04a662a) c5e78268d2efefcd2 35 14 19 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (17,11,true,0), (18,11,true,0), (16,11,false,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9ce51edbc04a662a) (edge c4781a4657d72e7b6) c5e78268d2efefcd2 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb7a1f8e86412e82f : PortOrder.Middle (edge cf8b0722c4a72aa53) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8b0722c4a72aa53) cb3642724aa656034 23 8 11 {0}
    [(1,0,false,0), (2,0,false,0), (7,0,false,0), (3,2,true,0), (12,7,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (13,7,false,0), (14,7,false,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8b0722c4a72aa53) (edge c4781a4657d72e7b6) cb3642724aa656034 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9705cdaffb99ebbd : Universal (edge cc86a81141566e049) 15 :=
  combine_pieces cc86a81141566e049 ca75e1665b73ff26a c76ad6d134ebb1c3d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c57f955a9a1a3c529) (by exact @c2266dbbf7a676734) (by decide) (by decide)

def c09d6963cfd1254e3 : Rule (edge c4bdb2e1dd1a33394) :=
  labelled_rule c4bdb2e1dd1a33394 c66e819babe5e1973 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @c2e8bd8e7033ed314) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c98994b0832fa7c8f : Rule (edge c4bdb2e1dd1a33394) :=
  labelled_rule c4bdb2e1dd1a33394 c4781a4657d72e7b6 cb4335ad22533501d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c276db01dbc14f0ac) (by decide) (by decide)

def c64a625070cffe3f8 : Rule (edge cd5d6bc4de99ddce7) :=
  labelled_rule cd5d6bc4de99ddce7 c624cec23a12aba71 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4)]).get
    5 5 (by exact @c30cc34a4d855f2f1) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c86c3380ea4f762c6 : Rule (edge cd5d6bc4de99ddce7) :=
  labelled_rule cd5d6bc4de99ddce7 c4781a4657d72e7b6 ca68f4879f8cf0192 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @ce2081c688a6750c9) (by decide) (by decide)

theorem c1684971b1ad524d7 : PortOrder.Middle (edge cbe2f84899dd416e9) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbe2f84899dd416e9) ccd2f6eac22fccee3 37 16 20 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (17,11,true,0), (18,11,true,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (19,11,true,0), (16,11,false,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbe2f84899dd416e9) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce6d4a9de8aa6ae67 : Rule (edge c736ce08a7084cacc) :=
  labelled_rule c736ce08a7084cacc c66e819babe5e1973 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 6 (by exact @c2e8bd8e7033ed314) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c2ec39e12ba064d6f : PortOrder.Middle (edge c21ad9d069112392c) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c21ad9d069112392c) cce0cee66269de201 20 9 12 {6}
    [(0,6,false,0), (11,6,false,0), (12,6,false,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c21ad9d069112392c) (edge c4781a4657d72e7b6) cce0cee66269de201 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cceec21d5e2b2d82a : PortOrder.Middle (edge c1d0ec7644b4cdd4c) 13 2 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1d0ec7644b4cdd4c) c3a4b6d0a7be84390 13 2 8 {2}
    [(0,2,false,0), (1,0,true,0), (3,2,true,0), (7,2,false,0), (8,2,false,0), (6,0,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1d0ec7644b4cdd4c) (edge c4781a4657d72e7b6) c3a4b6d0a7be84390 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3f9d2285e13efe0e : Rule (edge c1d0ec7644b4cdd4c) :=
  labelled_rule c1d0ec7644b4cdd4c c4781a4657d72e7b6 cd4b714aa94cdf409 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c2cf595783300fb69) (by decide) (by decide)

def ca2008bd12930826e : Rule (edge c1d0ec7644b4cdd4c) :=
  labelled_rule c1d0ec7644b4cdd4c c448bf76de8d5db53 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @c43698ff1da9d336a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c18d18ac1cf6adf11 : Rule (edge c1d0ec7644b4cdd4c) :=
  labelled_rule c1d0ec7644b4cdd4c c506505ea77394bb5 cb23d8d914d854495 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c68ac1a825e2fa465) (by decide) (by decide)

theorem c0e5d426d7c85af23 : Universal (edge cb5ba98022367039d) 11 :=
  combine_pieces cb5ba98022367039d c24fcced8f2a8fb0e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @c0b033d90cc63bfc9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c84e198262edeaee8 : Rule (edge cf1870bf8b4f025e5) :=
  labelled_rule cf1870bf8b4f025e5 c4781a4657d72e7b6 c2d9ba1508af1915e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c234fc7503f30b271) (by decide) (by decide)

theorem cfb8584514c4b405b : PortOrder.Middle (edge c407fb4ae0a333c69) 21 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c407fb4ae0a333c69) c64d7409049384c3a 21 9 13 {7}
    [(0,7,false,0), (12,7,false,0), (13,7,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,0,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c407fb4ae0a333c69) (edge c4781a4657d72e7b6) c64d7409049384c3a {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd4cdfbc9472a50d8 : Universal (edge c2fc177d90da7c564) 14 :=
  combine_pieces c2fc177d90da7c564 ce7947ca6cbb01957 cd4b714aa94cdf409 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 9 (by exact @c6e65cb480d534c6c) (by exact @c2cf595783300fb69) (by decide) (by decide)

def c1a7bfe35a4ce3cff : Rule (edge c845da41252aa8c32) :=
  labelled_rule c845da41252aa8c32 c394b89dcfd0e1655 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5]).get
    6 3 (by exact @cb437d1001207c9e0) (by exact @c23283b870e88006f) (by decide) (by decide)

def cada03086e3230e85 : Rule (edge c845da41252aa8c32) :=
  labelled_rule c845da41252aa8c32 c4781a4657d72e7b6 c4d9f2971d6cc4399 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c6ac3f6b68d4296ae) (by decide) (by decide)

theorem c64621ec1c0619959 : PortOrder.Middle (edge ca6249a731e2d5ded) 20 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca6249a731e2d5ded) c634477e6e7176970 20 9 14 {6}
    [(0,6,false,0), (11,6,false,0), (12,6,false,0), (1,0,true,0), (2,1,false,0), (10,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca6249a731e2d5ded) (edge c4781a4657d72e7b6) c634477e6e7176970 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c06b532f57be0067d : Universal (edge c92107ef1cf38083f) 15 :=
  combine_pieces c92107ef1cf38083f cd344c1dcc8319435 ce7947ca6cbb01957 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca5f757df4ddc3b52) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c01de659d7c20894c : Rule (edge cb0f24c45b51d27c9) :=
  labelled_rule cb0f24c45b51d27c9 c81dc28ffaecd895c c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inr (.inl 3)]).get
    5 4 (by exact @c7e6c3cb982081cff) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem ce9519c934701dece : Universal (edge c30e303f5b20c1439) 11 :=
  combine_pieces c30e303f5b20c1439 cd344c1dcc8319435 c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @ca5f757df4ddc3b52) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c3cc58f8d8808ad52 : PortOrder.Middle (edge c26660f3368356356) 22 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c26660f3368356356) c5415570151a43638 22 10 14 {7}
    [(0,7,false,0), (8,7,true,0), (12,7,false,0), (13,7,false,0), (2,0,true,0), (11,0,false,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,0,true,0), (9,7,true,0), (10,7,true,0), (14,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c26660f3368356356) (edge c4781a4657d72e7b6) c5415570151a43638 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c57c48d9e60e66adc : Universal (edge cf5f3d4f2c814f56f) 15 :=
  combine_pieces cf5f3d4f2c814f56f cd344c1dcc8319435 c76ad6d134ebb1c3d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca5f757df4ddc3b52) (by exact @c2266dbbf7a676734) (by decide) (by decide)

def c9a30cd1c37ddfabc : Rule (edge c7597bc2a2f701aa0) :=
  labelled_rule c7597bc2a2f701aa0 c394b89dcfd0e1655 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inr (.inl 3)]).get
    6 4 (by exact @cb437d1001207c9e0) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c0a6d5a68a68ce0f8 : Rule (edge c7597bc2a2f701aa0) :=
  labelled_rule c7597bc2a2f701aa0 c4781a4657d72e7b6 c3ff0bccecb92e51c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c72ca86e1e558363f) (by decide) (by decide)

theorem s53cap (r t : ℕ) : s53cost r t≤1 := by
  have core : s53coreCost t≤0 := by unfold s53coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s53coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s53cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c12a9b762ba49d87a : Universal (edge c99149b03615287e0) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c99149b03615287e0) 24 _ R ht size
  intro U _ R ht size
  exact c28db863ec4b99a1a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c4dcf7b7eccdf57c0 : Universal (edge c14616ac454dd049f) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c14616ac454dd049f) 26 _ R ht size
  intro U _ R ht size
  exact cd7e070ec2ffa6221.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ce87f16aaa8d442b7 : Universal (edge c0e106581d1ad2901) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c0e106581d1ad2901) 30 _ R ht size
  intro U _ R ht size
  exact c5549b73c8d224c93.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c403a984955459572 : Universal (edge c03f0c7f87d6baf0c) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c03f0c7f87d6baf0c) 32 _ R ht size
  intro U _ R ht size
  exact c45fffdc4ec812130.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cebf287ffd60c4895 : Universal (edge c67bb58aca71f83ed) 34 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c67bb58aca71f83ed) 34 _ R ht size
  intro U _ R ht size
  exact cc6c00e335aeef590.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ce0b65fca592855af : PortOrder.Middle (edge caa552cb2a2477cb0) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge caa552cb2a2477cb0) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caa552cb2a2477cb0) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c50345e648b2bb06c : PortOrder.Middle (edge cb829ee7b39038698) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb829ee7b39038698) c32df32ed0be155ff 26 12 14 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (13,8,true,0), (14,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb829ee7b39038698) (edge c4781a4657d72e7b6) c32df32ed0be155ff {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccfff33c2a9a2be50 : Rule (edge cf017c977bedeb8ea) :=
  labelled_rule cf017c977bedeb8ea c610b7f39ce6e06a1 cdf58c2b3109ea320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @ce2b7d1b75581a8d3) (by decide) (by decide)

def cc38fadc609af9f3c : Rule (edge cf77bd94d8c171395) :=
  labelled_rule cf77bd94d8c171395 c610b7f39ce6e06a1 c427fa205ae60c98c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c88731c63056a064e) (by decide) (by decide)

theorem cbb53c8edd2113655 : PortOrder.Middle (edge c4b6cc80d24099a61) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4b6cc80d24099a61) cdf0a28acf3bf3a76 37 15 19 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4b6cc80d24099a61) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc1801271de3b569e : Rule (edge c6b93df5ababede08) :=
  labelled_rule c6b93df5ababede08 c8fc51f7eb37c7936 c34c485c6517dd893 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @c9a42a21c55c730d0) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def ca5659a34f84bed05 : Rule (edge cf1fe41bd5b7351c6) :=
  labelled_rule cf1fe41bd5b7351c6 c8fc51f7eb37c7936 cdf58c2b3109ea320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 14 (by exact @c9a42a21c55c730d0) (by exact @ce2b7d1b75581a8d3) (by decide) (by decide)

def ccbc48718ef10c5df : Rule (edge c2dbcb521e7f35929) :=
  labelled_rule c2dbcb521e7f35929 c8fc51f7eb37c7936 c427fa205ae60c98c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c88731c63056a064e) (by decide) (by decide)

theorem c8974b551ba823031 : Universal (edge ce734f5fa4dafb8fe) 40 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge ce734f5fa4dafb8fe) 40 _ R ht size
  intro U _ R ht size
  exact c2c140a6fd0639050.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def c905d03599503ee90 : PortOrder.Rule (edge c16bbedc202a3c9ab) :=
  PortOrder.labelled c16bbedc202a3c9ab (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c14a1c5ab8183947e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c14a1c5ab8183947e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cae128bb9806212ef) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16bbedc202a3c9ab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c14a1c5ab8183947e c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf449d1501a762e8f : Universal (edge cd2e55709167534e2) 16 :=
  combine_pieces cd2e55709167534e2 c0b149af1820c471a cdaba38eb5d5c1354 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cf7b5129eaf284fbc) (by exact @c36b0a0bd9ff19c9c) (by decide) (by decide)

theorem s54cap (r t : ℕ) : s54cost r t≤1 := by
  have core : s54coreCost t≤0 := by unfold s54coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s54coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s54cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

noncomputable def c803e9b46e7d78564 : PortOrder.Rule (edge c70e251a014d3980c) :=
  PortOrder.labelled c70e251a014d3980c (PortOrder.four 0 3 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5b1192246c73d47f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5b1192246c73d47f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ce9a3d235b945639d) (by exact @c7227043c9b76d235))
    c3ddd9d3b68e8d543 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70e251a014d3980c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5b1192246c73d47f c506505ea77394bb5) p)) (c3ddd9d3b68e8d543 e.1) (c3ddd9d3b68e8d543 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cff515bdfe2f7b881 : PortOrder.Rule (edge c70e251a014d3980c) :=
  PortOrder.labelled c70e251a014d3980c (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5) (PortOrder.four_bounds c1fbf6d32ad0cb882 c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5 (by exact @cb9ea8b28f7e03af2) (by exact @c7227043c9b76d235) (by exact @c40082feee941cce2) (by exact @c7227043c9b76d235))
    c4284a3332e9c14dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70e251a014d3980c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5) p)) (c4284a3332e9c14dc e.1) (c4284a3332e9c14dc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c78b32790646c1623 : Universal (edge ce41c7c6747691491) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge ce41c7c6747691491) 24 _ R ht size
  intro U _ R ht size
  exact c6230a99d9df20f98.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c7ddd3aade17121fc : Universal (edge c800c1126daca5f85) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c800c1126daca5f85) 26 _ R ht size
  intro U _ R ht size
  exact c5f7626ae9c92394a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cae090a59176a7ea8 : Universal (edge cc6c7b748e81f161b) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cc6c7b748e81f161b) 30 _ R ht size
  intro U _ R ht size
  exact c930fd56d7824f34a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c5f169a34aecde141 : Universal (edge c40e4d6ab14d6160e) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c40e4d6ab14d6160e) 32 _ R ht size
  intro U _ R ht size
  exact c256bdc60a6265b4c.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem caf0e4b134914277c : PortOrder.Middle (edge c268832d82e497c36) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c268832d82e497c36) c4ebe8a20e51268a3 33 11 17 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,true,0), (14,12,true,0), (15,12,true,0), (11,10,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c268832d82e497c36) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c94491c79e14a0109 : PortOrder.Middle (edge cb0ea6e5c8bfa3fd5) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb0ea6e5c8bfa3fd5) cb5dc4e7868a62086 24 10 13 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (11,8,true,0), (12,8,true,0), (13,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb0ea6e5c8bfa3fd5) (edge c4781a4657d72e7b6) cb5dc4e7868a62086 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3e1abbc6d5c1aa2d : Rule (edge c3dfe50edbf9c4a89) :=
  labelled_rule c3dfe50edbf9c4a89 c23c160a343dda29e c6464f769be7a6ce3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @ccd5e728ee1a84c97) (by decide) (by decide)

def c50d6fcc653f31ca4 : Rule (edge c3dfe50edbf9c4a89) :=
  labelled_rule c3dfe50edbf9c4a89 c2b5aba9b6593f4c5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @ca8df79e6bd3644ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ceb8286eaf5332b54 : PortOrder.Middle (edge c208796a9a5f956cb) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c208796a9a5f956cb) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,true,0), (16,12,true,0), (11,10,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c208796a9a5f956cb) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c31a74fc06c153865 : PortOrder.Middle (edge cf65e3720f88b4b54) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf65e3720f88b4b54) c32df32ed0be155ff 26 12 14 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (7,6,false,0), (4,2,true,0), (13,8,true,0), (14,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf65e3720f88b4b54) (edge c4781a4657d72e7b6) c32df32ed0be155ff {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c43602bc370d19ded : Rule (edge c9cc955fbd41ceaf5) :=
  labelled_rule c9cc955fbd41ceaf5 c610b7f39ce6e06a1 c6464f769be7a6ce3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @c3ce7e2d578d5b7e1) (by exact @ccd5e728ee1a84c97) (by decide) (by decide)

def c17dec29c4a9d9e26 : Rule (edge c9cc955fbd41ceaf5) :=
  labelled_rule c9cc955fbd41ceaf5 cac6cca60c976d8b9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c2d0032f94a20f2a0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c708d03f0359c0d75 : Rule (edge ce32bf66885d3c521) :=
  labelled_rule ce32bf66885d3c521 c506505ea77394bb5 c626c34425d9a1c4e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @cd689ca1f9ffb3395) (by decide) (by decide)

theorem cfa07ef14eff7745b : PortOrder.Middle (edge cc24fa6e7a149fa55) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc24fa6e7a149fa55) cdf0a28acf3bf3a76 37 15 19 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,true,0), (11,10,false,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc24fa6e7a149fa55) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd8f7b672eb1b619d : Rule (edge cd87bd5ec55487cf9) :=
  labelled_rule cd87bd5ec55487cf9 c8fc51f7eb37c7936 c6464f769be7a6ce3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @c9a42a21c55c730d0) (by exact @ccd5e728ee1a84c97) (by decide) (by decide)

theorem ced8e6ffbf3aeae1e : Universal (edge c26225b0940bf1df9) 40 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c26225b0940bf1df9) 40 _ R ht size
  intro U _ R ht size
  exact c98d73a6503ccf094.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem s55cap (r t : ℕ) : s55cost r t≤1 := by
  have core : s55coreCost t≤0 := by unfold s55coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s55coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s55cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

noncomputable def ce138b4e830c305c5 : PortOrder.Rule (edge c47ae0e481ce0ee65) :=
  PortOrder.labelled c47ae0e481ce0ee65 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e ce36f3379ca5c856e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cf6e31052a120d75e ce36f3379ca5c856e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7a9b827b73cf5980) (by exact @cacd6b21724f7f390) (by exact @c7227043c9b76d235))
    cea788df63c2b85d5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c47ae0e481ce0ee65.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cf6e31052a120d75e ce36f3379ca5c856e c506505ea77394bb5) p)) (cea788df63c2b85d5 e.1) (cea788df63c2b85d5 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3dea875bfe87b917 : PortOrder.Middle (edge ca989cace031e6a43) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca989cace031e6a43) c933e03fe85f57dc0 29 9 15 {12}
    [(0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (6,5,true,0), (13,12,true,0), (7,6,false,0), (8,6,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca989cace031e6a43) (edge c4781a4657d72e7b6) c933e03fe85f57dc0 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4bde3b48694b947e : PortOrder.Middle (edge c4c6f6714dff42e33) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4c6f6714dff42e33) c8d212dc4a4c4f098 14 6 7 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4c6f6714dff42e33) (edge c4781a4657d72e7b6) c8d212dc4a4c4f098 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbaf242e6af67b8fb : Rule (edge ce2656a20148c8082) :=
  labelled_rule ce2656a20148c8082 cee4e89ea49b3bb5f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @cbc88c0f551c76ead) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cafc949b68f672332 : Rule (edge ce2656a20148c8082) :=
  labelled_rule ce2656a20148c8082 c506505ea77394bb5 cb6ba850dd84b4467 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c611905f64be89c8d) (by decide) (by decide)

theorem c9d7d458a2c6e698f : PortOrder.Middle (edge cf58c87a7668a8066) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf58c87a7668a8066) ce5e1d574d923ed61 31 9 16 {12}
    [(0,12,false,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (6,5,true,0), (13,12,true,0), (14,12,true,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf58c87a7668a8066) (edge c4781a4657d72e7b6) ce5e1d574d923ed61 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c655e7a01dfdd96b5 : Rule (edge c2dd873e3dbd17a57) :=
  labelled_rule c2dd873e3dbd17a57 c4038fb9b25c265fd c40ef99207b7ed28b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @ce65416196645ba45) (by decide) (by decide)

theorem c73fd0b458852a020 : PortOrder.Middle (edge cea7008813f36cad1) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cea7008813f36cad1) c4ebe8a20e51268a3 33 11 17 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (6,5,true,0), (15,12,true,0), (7,6,false,0), (8,6,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cea7008813f36cad1) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf2e0148dcea75995 : Rule (edge c67b5206dbb3d89c8) :=
  labelled_rule c67b5206dbb3d89c8 c506505ea77394bb5 c5aee6fbf7ecfe1d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cdd34862c3ade2d81) (by decide) (by decide)

def cd71c27427cac9350 : Rule (edge c67b5206dbb3d89c8) :=
  labelled_rule c67b5206dbb3d89c8 c23c160a343dda29e cfbb457d060ee95f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c7d5d88816b7116c4 : Rule (edge c67b5206dbb3d89c8) :=
  labelled_rule c67b5206dbb3d89c8 c6908af8c87dfe9b6 c34c48e5c53b21761 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 11 (by exact @cad6b16d14ebaaee9) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

def c61bd619ad7e49518 : Rule (edge c9b6be4249e867711) :=
  labelled_rule c9b6be4249e867711 c23c160a343dda29e c40ef99207b7ed28b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @ce65416196645ba45) (by decide) (by decide)

theorem c3bc3b552b66aeb97 : PortOrder.Middle (edge cc8fa664327d0a9d7) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc8fa664327d0a9d7) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (6,5,true,0), (7,6,false,0), (8,6,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc8fa664327d0a9d7) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c71d58e94fcb9037e : Rule (edge cc049fe2f0eabb6d4) :=
  labelled_rule cc049fe2f0eabb6d4 c610b7f39ce6e06a1 c40ef99207b7ed28b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @ce65416196645ba45) (by decide) (by decide)

def c0978a40963960207 : Rule (edge c781525f525e11f87) :=
  labelled_rule c781525f525e11f87 c610b7f39ce6e06a1 cfbb457d060ee95f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 7 (by exact @c3ce7e2d578d5b7e1) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def cdbc61a85f626a31c : Rule (edge c781525f525e11f87) :=
  labelled_rule c781525f525e11f87 c506505ea77394bb5 c9e40b6e6ebdf5146 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c12425b4b56743a89) (by decide) (by decide)

def c4cdde35ec5452bdb : Rule (edge c781525f525e11f87) :=
  labelled_rule c781525f525e11f87 c6908af8c87dfe9b6 c96c41e37559dd2b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @cbc9e560ed3051062) (by decide) (by decide)

theorem c79e80e10b5294864 : PortOrder.Middle (edge c0c223e5c9f384fb4) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0c223e5c9f384fb4) cdf0a28acf3bf3a76 37 15 19 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (10,9,false,0), (3,2,true,0), (4,2,true,0), (11,10,true,0), (7,6,false,0), (8,6,false,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0c223e5c9f384fb4) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2c4742c713c3f348 : Rule (edge c52e347ee5ed89c79) :=
  labelled_rule c52e347ee5ed89c79 c8fc51f7eb37c7936 c40ef99207b7ed28b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @ce65416196645ba45) (by decide) (by decide)

def c53d69582754ae28a : Rule (edge c2a294b09280f5d0a) :=
  labelled_rule c2a294b09280f5d0a c8fc51f7eb37c7936 cfbb457d060ee95f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 7 (by exact @c9a42a21c55c730d0) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem s56cap (r t : ℕ) : s56cost r t≤1 := by
  have core : s56coreCost t≤0 := by unfold s56coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s56coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s56cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c7510264fea5dbd70 : Universal (edge c2f47caf7cc521968) 7 :=
  combine_pieces c2f47caf7cc521968 c3b0f123aaa6b3031 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4]).get
    5 2 (by exact @cbbf4991c1b0fd9d4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cbaef5d9765ff4139 : Rule (edge c394433831b5035d4) :=
  labelled_rule c394433831b5035d4 c6908af8c87dfe9b6 c6464f769be7a6ce3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @cad6b16d14ebaaee9) (by exact @ccd5e728ee1a84c97) (by decide) (by decide)

noncomputable def ca06c6796e55016fd : PortOrder.Rule (edge c8492c28afe909291) :=
  PortOrder.labelled c8492c28afe909291 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 ce36f3379ca5c856e c506505ea77394bb5) (PortOrder.four_bounds c1fbf6d32ad0cb882 c506505ea77394bb5 ce36f3379ca5c856e c506505ea77394bb5 (by exact @cb9ea8b28f7e03af2) (by exact @c7227043c9b76d235) (by exact @cacd6b21724f7f390) (by exact @c7227043c9b76d235))
    c4284a3332e9c14dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8492c28afe909291.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 ce36f3379ca5c856e c506505ea77394bb5) p)) (c4284a3332e9c14dc e.1) (c4284a3332e9c14dc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cee37a1d018643c65 : PortOrder.Middle (edge c735154308d743422) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c735154308d743422) c933e03fe85f57dc0 29 9 15 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (10,9,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c735154308d743422) (edge c4781a4657d72e7b6) c933e03fe85f57dc0 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2fcfbb17315403f3 : Rule (edge c2db9dc466ab704c7) :=
  labelled_rule c2db9dc466ab704c7 c333a878e83ea8d96 c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

def cebd2e296cad348ea : Rule (edge c2db9dc466ab704c7) :=
  labelled_rule c2db9dc466ab704c7 c506505ea77394bb5 c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

def cd0922e0f61f286ea : Rule (edge c2db9dc466ab704c7) :=
  labelled_rule c2db9dc466ab704c7 c1fbf6d32ad0cb882 c9ccb01468c3fceac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @cb9ea8b28f7e03af2) (by exact @c443124cb0b2551c5) (by decide) (by decide)

def c2f76c862e69433af : Rule (edge c4ada01250e64a010) :=
  labelled_rule c4ada01250e64a010 c6908af8c87dfe9b6 c641e1be9abc0de57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 10 (by exact @cad6b16d14ebaaee9) (by exact @ca92a0179c2fbb67e) (by decide) (by decide)

theorem c1622588c67741212 : PortOrder.Middle (edge cf26e1e5652dda569) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf26e1e5652dda569) ce5e1d574d923ed61 31 9 16 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (10,9,true,0), (14,12,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf26e1e5652dda569) (edge c4781a4657d72e7b6) ce5e1d574d923ed61 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7a23e9b71b81bd1b : Rule (edge c505d8983b6d8b4f7) :=
  labelled_rule c505d8983b6d8b4f7 c4038fb9b25c265fd c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

theorem c8ec51b31e3aa691a : PortOrder.Middle (edge cb1067a14330626d5) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb1067a14330626d5) c4ebe8a20e51268a3 33 11 17 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (10,9,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb1067a14330626d5) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce35171bf7fa4305d : Universal (edge c3d4be891226ccf38) 10 :=
  combine_pieces c3d4be891226ccf38 c7517c4eb6b9365ab c1c673f7df4c6e187 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @c33502228f278a7e3) (by exact @c2517a0107f3f2b6b) (by decide) (by decide)

def c28460bd88eb4b67d : Rule (edge ccb5f53556ab892c4) :=
  labelled_rule ccb5f53556ab892c4 c23c160a343dda29e c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

theorem c6c21aea0f87e9e97 : PortOrder.Middle (edge cf319c2063550b2ff) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf319c2063550b2ff) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (10,9,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf319c2063550b2ff) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cca955c1c75af0185 : Rule (edge cc8ae086107014b1b) :=
  labelled_rule cc8ae086107014b1b c610b7f39ce6e06a1 c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 5 (by exact @c3ce7e2d578d5b7e1) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

theorem c62ab3f0fdf8302f9 : Universal (edge c94b62a47af393b45) 12 :=
  combine_pieces c94b62a47af393b45 c69d8d0d152c89ee5 c1c673f7df4c6e187 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @cc9f72d394a53c4be) (by exact @c2517a0107f3f2b6b) (by decide) (by decide)

theorem cddc5f93de71f8e96 : PortOrder.Middle (edge cca76c7e7be90e61c) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cca76c7e7be90e61c) cdf0a28acf3bf3a76 37 15 19 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,false,0), (6,5,true,0), (10,9,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cca76c7e7be90e61c) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb860be86f7d4d842 : Rule (edge cfabf28dfd73f17ab) :=
  labelled_rule cfabf28dfd73f17ab c8fc51f7eb37c7936 c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 5 (by exact @c9a42a21c55c730d0) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

theorem c6270755c521e48b8 : Universal (edge ccf0cfb2b689c2132) 14 :=
  combine_pieces ccf0cfb2b689c2132 c014a5221047c15a2 c1c673f7df4c6e187 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @cc8b27ec988f3f5f0) (by exact @c2517a0107f3f2b6b) (by decide) (by decide)

theorem s57cap (r t : ℕ) : s57cost r t≤1 := by
  have core : s57coreCost t≤0 := by unfold s57coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s57coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s57cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c8516f48ec7bd556e : Universal (edge c851ea67f6066d784) 8 :=
  combine_pieces c851ea67f6066d784 cb073d086e392e54b c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @c57b6c9d4189468ba) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c9816595a79116329 : Rule (edge cdb3800160aabe5bc) :=
  labelled_rule cdb3800160aabe5bc c6908af8c87dfe9b6 cfbb457d060ee95f4 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @cad6b16d14ebaaee9) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c5de760347146ec2d : Rule (edge c5f980b2a79ddcff0) :=
  labelled_rule c5f980b2a79ddcff0 c6908af8c87dfe9b6 c40ef99207b7ed28b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @cad6b16d14ebaaee9) (by exact @ce65416196645ba45) (by decide) (by decide)

theorem cc79caa3f2554a7da : PortOrder.Middle (edge c08080486a183fdcb) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c08080486a183fdcb) c933e03fe85f57dc0 29 9 15 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (11,10,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c08080486a183fdcb) (edge c4781a4657d72e7b6) c933e03fe85f57dc0 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9ffcfe4e814bbfd6 : PortOrder.Middle (edge c62a98f7b88d98c39) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c62a98f7b88d98c39) c929e7685e07e06bf 22 8 11 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c62a98f7b88d98c39) (edge c4781a4657d72e7b6) c929e7685e07e06bf {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c41ba736093d5c226 : PortOrder.Middle (edge ca9cf8610616dfd2f) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca9cf8610616dfd2f) c406bf5c9e75c1b91 16 6 8 {6}
    [(0,6,false,0), (1,0,true,0), (2,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca9cf8610616dfd2f) (edge c4781a4657d72e7b6) c406bf5c9e75c1b91 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c216d21aca99f7de5 : Universal (edge ce1d2488b8a7876e7) 9 :=
  combine_pieces ce1d2488b8a7876e7 c39922b1b82fd3bdd c6e77db722af89dad ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @cc53fc52c7c0a82ab) (by decide) (by decide)

theorem ca190c863f0c5ff09 : Universal (edge c2f3c273f9d50b9a3) 10 :=
  combine_pieces c2f3c273f9d50b9a3 c4be518ce6c2676cb cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @c4e3e8cfaec9787c5) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c55c0b4213f85a741 : PortOrder.Middle (edge cb16d1fec6b431020) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb16d1fec6b431020) ce5e1d574d923ed61 31 9 16 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (10,9,false,0), (11,10,true,0), (6,5,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb16d1fec6b431020) (edge c4781a4657d72e7b6) ce5e1d574d923ed61 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c858fa1028e33e63d : PortOrder.Middle (edge ca05be52444c51056) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca05be52444c51056) c1a6a3076a811f078 24 8 12 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (12,9,true,0), (13,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca05be52444c51056) (edge c4781a4657d72e7b6) c1a6a3076a811f078 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c569c81033bb6d9b4 : Universal (edge cd879b4bf1796b8e8) 13 :=
  combine_pieces cd879b4bf1796b8e8 c7f26bb9220e70106 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

theorem ca17f199e597f65dd : PortOrder.Middle (edge c98f35a80d9f9560d) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c98f35a80d9f9560d) c4ebe8a20e51268a3 33 11 17 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (11,10,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c98f35a80d9f9560d) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c50e3aa7fc4b16197 : PortOrder.Middle (edge c2337d8ea67d34677) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2337d8ea67d34677) c411b880b2fcf8215 26 10 13 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (13,9,true,0), (14,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2337d8ea67d34677) (edge c4781a4657d72e7b6) c411b880b2fcf8215 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c19bbb56504fd4bd8 : Universal (edge c4505d2990c44f6bc) 14 :=
  combine_pieces c4505d2990c44f6bc c7517c4eb6b9365ab c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

def c4d1a8e79de78c298 : Rule (edge c1f1934c017ea34be) :=
  labelled_rule c1f1934c017ea34be c23c160a343dda29e cb073d086e392e54b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c57b6c9d4189468ba) (by decide) (by decide)

def c2483411d6b1ab22b : Rule (edge cfa122af219690bfc) :=
  labelled_rule cfa122af219690bfc c23c160a343dda29e ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c8a57bd62eaf3c0fe : Rule (edge cfa122af219690bfc) :=
  labelled_rule cfa122af219690bfc c605953290722a280 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 0 (by exact @c7c898b258077d730) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2fd5b5da44999055 : Rule (edge c1f1934c017ea34be) :=
  labelled_rule c1f1934c017ea34be c6908af8c87dfe9b6 c8441b223f2a7b498 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 12 (by exact @cad6b16d14ebaaee9) (by exact @c81aecfe3c6b78b14) (by decide) (by decide)

theorem c69fa6104653ca7b5 : Universal (edge c106708fca15741b6) 8 :=
  combine_pieces c106708fca15741b6 cb073d086e392e54b cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @c57b6c9d4189468ba) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c336655a57e70a5f6 : PortOrder.Middle (edge c30707927381278c0) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c30707927381278c0) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,false,0), (3,2,false,0), (11,10,true,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c30707927381278c0) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1665c19776a5d1a5 : PortOrder.Middle (edge c9abba6be6aa075e5) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9abba6be6aa075e5) c45437ef1cb5c9657 28 12 14 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (4,3,false,0), (8,7,true,0), (5,3,false,0), (14,9,true,0), (15,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9abba6be6aa075e5) (edge c4781a4657d72e7b6) c45437ef1cb5c9657 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c31fd632d45a79801 : Universal (edge c293425cbbe488f99) 15 :=
  combine_pieces c293425cbbe488f99 c69d8d0d152c89ee5 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

def c083faf1731b7a39d : Rule (edge c996d5186ea5eed9c) :=
  labelled_rule c996d5186ea5eed9c c610b7f39ce6e06a1 cb073d086e392e54b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @c57b6c9d4189468ba) (by decide) (by decide)

def cb7e334b002be5415 : Rule (edge c996d5186ea5eed9c) :=
  labelled_rule c996d5186ea5eed9c c506505ea77394bb5 c1ae7c0dc44670721 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c1666395fc06061d1) (by decide) (by decide)

def c6631d2a72a975c35 : Rule (edge c996d5186ea5eed9c) :=
  labelled_rule c996d5186ea5eed9c c6908af8c87dfe9b6 c98c41abdd769445d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @c13dfb7f88682df08) (by decide) (by decide)

theorem c63ce3dc3d1824c76 : Universal (edge c70ab72bdda2a5292) 18 :=
  combine_pieces c70ab72bdda2a5292 c014a5221047c15a2 ca0efb24cf7dab243 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 10 (by exact @cc8b27ec988f3f5f0) (by exact @cf4fcb45eacd2f88b) (by decide) (by decide)

theorem cb6feff9ef812932e : PortOrder.Middle (edge c1b6daf31778a29db) 31 14 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1b6daf31778a29db) c8f78a10401722df6 31 14 20 {2}
    [(1,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,true,0), (13,12,false,0), (14,12,false,0), (11,10,false,0), (15,12,false,0), (3,2,true,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1b6daf31778a29db) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5525e0be86c56861 : PortOrder.Middle (edge cbd119c7543c6bb01) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbd119c7543c6bb01) c590f4b4084deab87 23 9 12 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (4,3,false,0), (8,7,true,0), (5,3,false,0), (11,9,true,0), (12,9,true,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbd119c7543c6bb01) (edge c4781a4657d72e7b6) c590f4b4084deab87 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c13bd8c028f36a816 : Universal (edge cb7fa4919296f99b1) 9 :=
  combine_pieces cb7fa4919296f99b1 cab09b8411fb99fe2 ca966c5092c698991 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @c30a81c0e10b8ef08) (by exact @ce1804c1bf8fb7a48) (by decide) (by decide)

def c512fb770c07ad95d : Rule (edge c3e141f9a48806c9f) :=
  labelled_rule c3e141f9a48806c9f c506505ea77394bb5 c262a541c7ccecc2e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @ce02a055805c840fa) (by decide) (by decide)

theorem c160c3c8a4d361005 : Universal (edge c2757387ba4853871) 8 :=
  combine_pieces c2757387ba4853871 cb073d086e392e54b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    8 1 (by exact @c57b6c9d4189468ba) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c55c86de47e8ac674 : PortOrder.Middle (edge cb9c9c76bf81e81e0) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb9c9c76bf81e81e0) c1ebbbc198bae9516 14 6 8 {5}
    [(0,5,false,0), (9,5,false,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb9c9c76bf81e81e0) (edge c4781a4657d72e7b6) c1ebbbc198bae9516 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c004f419f6c4b2aae : Universal (edge c82c82381ad0d0a22) 10 :=
  combine_pieces c82c82381ad0d0a22 cf8a697b464396f3e cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 2 (by exact @c4d915ec883deb1be) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c3d5b01abe1c22b79 : Universal (edge c5e8e8bd45cc35183) 8 :=
  combine_pieces c5e8e8bd45cc35183 ce89d25a94bf5bcc7 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    8 1 (by exact @cae22c2ba68a9242e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c93f946a66fb60b1c : PortOrder.Middle (edge c7e9e9dd0d287ec27) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7e9e9dd0d287ec27) ca9be99d7aa7dc295 21 8 10 {8}
    [(0,8,true,0), (12,8,true,0), (1,0,false,0), (5,0,false,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (9,8,false,0), (7,6,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7e9e9dd0d287ec27) (edge c4781a4657d72e7b6) ca9be99d7aa7dc295 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c15b0f6fe5938d12f : Universal (edge c86dedf99da032426) 11 :=
  combine_pieces c86dedf99da032426 c40ef99207b7ed28b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @ce65416196645ba45) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ce237028d54ee312f : PortOrder.Middle (edge c871c9fca79897ed9) 33 15 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c871c9fca79897ed9) ce1818aa41ecf3b9a 33 15 21 {2}
    [(1,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (11,10,false,0), (17,12,false,0), (3,2,true,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c871c9fca79897ed9) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2b6ec607fdd59a61 : PortOrder.Middle (edge c7eb04a33d5b23eab) 24 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7eb04a33d5b23eab) c693ddb691f1939ff 24 8 13 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (11,9,true,0), (12,9,true,0), (14,9,true,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7eb04a33d5b23eab) (edge c4781a4657d72e7b6) c693ddb691f1939ff {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c575f33c5efb0a030 : Universal (edge c696e8604e3a8e2cf) 14 :=
  combine_pieces c696e8604e3a8e2cf ca282e1e1c9e3dbd2 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

def cfe4a208ae1737c39 : Rule (edge c27e04915d62d7b6f) :=
  labelled_rule c27e04915d62d7b6f c506505ea77394bb5 c0cfc4a19643e0388 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c1de796ab92543e06) (by decide) (by decide)

theorem c1a783008de6715dc : Universal (edge c753dc4a4e4475ee3) 12 :=
  combine_pieces c753dc4a4e4475ee3 c00657bb1da235ff4 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @cd0e498507b21be68) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem cf28fa00bd410d000 : PortOrder.Middle (edge c8f2c62a25e79ddc4) 35 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8f2c62a25e79ddc4) c2d5a1d065baed4d5 35 16 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (11,10,false,0), (18,12,false,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8f2c62a25e79ddc4) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf1fa0c860060d0f4 : Rule (edge cb0f061ef26490b32) :=
  labelled_rule cb0f061ef26490b32 c23c160a343dda29e c870eacca8c3f15c1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c4d07265b8d7e223e) (by decide) (by decide)

theorem c98606a119477ae10 : PortOrder.Middle (edge c73a185111ba86cf8) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c73a185111ba86cf8) c2458584ec7926c72 26 10 14 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,false,0), (4,3,false,0), (8,7,true,0), (5,3,false,0), (12,9,true,0), (14,9,true,0), (15,9,true,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c73a185111ba86cf8) (edge c4781a4657d72e7b6) c2458584ec7926c72 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c30f994da8244c4c5 : Universal (edge c3fe772e62db25079) 15 :=
  combine_pieces c3fe772e62db25079 c7ee418bb889beef0 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

def cbc6a8bbc92fa0589 : Rule (edge c285d10e66bf573d0) :=
  labelled_rule c285d10e66bf573d0 c506505ea77394bb5 c02a572bfe60ed656 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c200e103c4e6af027) (by decide) (by decide)

def c2341bd8dd1a5c0c1 : Rule (edge c285d10e66bf573d0) :=
  labelled_rule c285d10e66bf573d0 c6908af8c87dfe9b6 c180e530059dd5d31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @cf13d12ecd9e549c6) (by decide) (by decide)

theorem cf71886b66e4b34dc : Universal (edge c0c5c2a001e600a21) 18 :=
  combine_pieces c0c5c2a001e600a21 c7f27ef9b1f26ba5f ca0efb24cf7dab243 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 10 (by exact @c5386fa7250073d7f) (by exact @cf4fcb45eacd2f88b) (by decide) (by decide)

theorem cf7d0b85159a4be82 : PortOrder.Middle (edge c5fbc29a3788d6410) 25 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5fbc29a3788d6410) cca7161faae6e9513 25 11 15 {3}
    [(2,3,true,0), (0,2,true,0), (1,0,false,0), (6,0,false,0), (9,0,false,0), (7,6,true,0), (10,9,false,0), (11,9,false,0), (8,7,false,0), (12,9,false,0), (4,3,true,0), (5,3,true,0), (13,9,true,0), (14,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5fbc29a3788d6410) (edge c4781a4657d72e7b6) cca7161faae6e9513 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3915ee6b7b0f843f : Universal (edge ccec6f147624ae7c9) 14 :=
  combine_pieces ccec6f147624ae7c9 c52f71ffa3a6dcd08 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

def c6e09fc4967429646 : Rule (edge c5806b6cdb00745f1) :=
  labelled_rule c5806b6cdb00745f1 c506505ea77394bb5 c7acee85fbfead92c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cd22575bb4484ba87) (by decide) (by decide)

theorem c54ce75d8f0d2d859 : Universal (edge cfed0c04d4c780fd3) 8 :=
  combine_pieces cfed0c04d4c780fd3 ce89d25a94bf5bcc7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    8 2 (by exact @cae22c2ba68a9242e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c50a1391eb4d96a4c : Universal (edge cd98d2b6620d7c8c4) 13 :=
  combine_pieces cd98d2b6620d7c8c4 c0414bc8913afa25c cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @cb24b38a21818febe) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c84ebb93d9dd37e4c : PortOrder.Middle (edge c396befb880403e3f) 26 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c396befb880403e3f) c3996d74ac5c38a12 26 11 15 {3}
    [(2,3,true,0), (0,2,true,0), (1,0,false,0), (6,0,false,0), (9,0,false,0), (7,6,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (8,7,false,0), (15,9,false,0), (4,3,true,0), (5,3,true,0), (13,9,true,0), (14,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c396befb880403e3f) (edge c4781a4657d72e7b6) c3996d74ac5c38a12 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0ba4fa7a77902d27 : Universal (edge cdf63d40fac41bffd) 15 :=
  combine_pieces cdf63d40fac41bffd c2be4a491bcf37cda c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

theorem c7300c6e612ebdc9e : Universal (edge c794be7898d8cac03) 10 :=
  combine_pieces c794be7898d8cac03 c39d57df3846eacf5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @c5d2b56d8e289e00d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c14e7f99fa8d4166f : Universal (edge c89fd61fdf89d2860) 16 :=
  combine_pieces c89fd61fdf89d2860 c31d17886ba6705b4 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @cbcbf59c26279884c) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c002929e794e5a7cf : PortOrder.Middle (edge c3a01ae4666f92916) 27 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3a01ae4666f92916) c2458584ec7926c72 27 12 15 {9}
    [(0,9,true,0), (13,9,true,0), (14,9,true,0), (15,9,true,0), (1,0,false,0), (2,0,false,0), (6,0,false,0), (3,2,false,0), (7,6,true,0), (4,3,true,0), (8,7,false,0), (5,3,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3a01ae4666f92916) (edge c4781a4657d72e7b6) c2458584ec7926c72 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c47e34d6455be791b : Universal (edge cfe2a23d613689847) 15 :=
  combine_pieces cfe2a23d613689847 cdc02e8a138f99634 c7096fd276e3845a3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca56b91a581e8b1a1) (by exact @c08a99a59fd7b37b5) (by decide) (by decide)

theorem c19c39374f5a4379c : Universal (edge cf9ec29f99013da9b) 11 :=
  combine_pieces cf9ec29f99013da9b c40ef99207b7ed28b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @ce65416196645ba45) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf57c07a76de960bd : Universal (edge cdfd61b79f058d0e8) 8 :=
  combine_pieces cdfd61b79f058d0e8 ce89d25a94bf5bcc7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @cae22c2ba68a9242e) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s58cap (r t : ℕ) : s58cost r t≤1 := by
  have core : s58coreCost t≤0 := by unfold s58coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s58coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s58cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

def c98f04b90be0140df : Rule (edge c8cdac47cc4e5eb49) :=
  labelled_rule c8cdac47cc4e5eb49 c6908af8c87dfe9b6 c3b0f123aaa6b3031 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cad6b16d14ebaaee9) (by exact @cbbf4991c1b0fd9d4) (by decide) (by decide)

theorem c8a0d1efd89dc6b54 : PortOrder.Middle (edge ce203a2a17bb46daf) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce203a2a17bb46daf) c933e03fe85f57dc0 29 9 15 {12}
    [(0,12,false,0), (13,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce203a2a17bb46daf) (edge c4781a4657d72e7b6) c933e03fe85f57dc0 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce78340f76cd00300 : PortOrder.Middle (edge c07ee2027f88bdb5e) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c07ee2027f88bdb5e) c929e7685e07e06bf 22 10 11 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,true,0), (4,3,false,0), (5,3,false,0), (8,7,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c07ee2027f88bdb5e) (edge c4781a4657d72e7b6) c929e7685e07e06bf {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c71adfbc9eee0282f : Rule (edge c7ce723727a6da5ac) :=
  labelled_rule c7ce723727a6da5ac c333a878e83ea8d96 c4bd3ec38832c2077 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c486ab4988dcb52bc) (by decide) (by decide)

theorem ce6ac31915ffd772c : PortOrder.Middle (edge c44f9b11cbe6d4862) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c44f9b11cbe6d4862) ce5e1d574d923ed61 31 9 16 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c44f9b11cbe6d4862) (edge c4781a4657d72e7b6) ce5e1d574d923ed61 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc3604473bf15512c : Rule (edge ce8ee1637d74c74bf) :=
  labelled_rule ce8ee1637d74c74bf c4038fb9b25c265fd c4bd3ec38832c2077 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c486ab4988dcb52bc) (by decide) (by decide)

def cc6abf8bf762dd0f6 : Rule (edge ce8ee1637d74c74bf) :=
  labelled_rule ce8ee1637d74c74bf c1fbf6d32ad0cb882 cd94353972522695a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @cb9ea8b28f7e03af2) (by exact @cba2842b6c4153e2c) (by decide) (by decide)

theorem c23bc72456f6032a4 : PortOrder.Middle (edge c643706ed88119983) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c643706ed88119983) c4ebe8a20e51268a3 33 11 17 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c643706ed88119983) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cdd149637ffeb6f8b : Rule (edge c6f55f32aff069fa4) :=
  labelled_rule c6f55f32aff069fa4 c23c160a343dda29e c4bd3ec38832c2077 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c486ab4988dcb52bc) (by decide) (by decide)

theorem cec9537dcd718c711 : PortOrder.Middle (edge cce7c5bffe7ea80cf) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cce7c5bffe7ea80cf) c6f4c42ad2995fc58 35 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (1,0,true,0), (5,0,true,0), (9,0,true,0), (2,1,true,0), (6,5,true,0), (10,9,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,10,false,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cce7c5bffe7ea80cf) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c462ff2b892a8758a : Universal (edge c03b28a534c5d34ec) 12 :=
  combine_pieces c03b28a534c5d34ec c69d8d0d152c89ee5 c3ae60d11c0d8aa67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 5 (by exact @cc9f72d394a53c4be) (by exact @c507c734c731db5af) (by decide) (by decide)

def cbd547948bacbfc61 : Rule (edge c4ea8858c7f33a06a) :=
  labelled_rule c4ea8858c7f33a06a c610b7f39ce6e06a1 c4bd3ec38832c2077 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @c486ab4988dcb52bc) (by decide) (by decide)

theorem c7a2c6cbc9c6d65e5 : PortOrder.Middle (edge c69ac80ed290e1035) 31 14 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c69ac80ed290e1035) c8f78a10401722df6 31 14 20 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c69ac80ed290e1035) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

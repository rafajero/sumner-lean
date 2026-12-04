import Sumner_PureSites01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g94 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g95 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1)]

def g96 : Edges 8 := [(0,1), (0,5), (1,2), (3,2), (4,2), (6,5), (7,5)]

theorem boundg95 : Universal (edge g95) 12 :=
  LeafCertificates.relabel g95 PortBatch.g540 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg540) (by decide)

theorem boundg96 : Universal (edge g96) 12 :=
  LeafCertificates.relabel g96 PortBatch.g661 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg661) (by decide)

theorem boundg94 : Universal (edge g94) 19 :=
  combine_pieces g94 g95 g96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    12 12 (by exact @boundg95) (by exact @boundg96) (by decide) (by decide)

noncomputable def site016043136v0 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,0,true,2,LeafCertificates.tail PortBatch.entry016043136.tree 0 true g94 19 2
    (by exact @PortBatch.case016043136) (by exact @boundg94) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g97 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g98 : Edges 9 := [(1,0), (1,2), (1,6), (2,3), (4,3), (5,3), (7,6), (8,6)]

def g99 : Edges 6 := [(1,0), (1,2), (1,3), (1,4), (5,0)]

def g100 : Edges 8 := [(1,2), (3,2), (4,2), (6,5), (7,5)]

def g101 : Edges 4 := [(0,1), (2,1), (3,1)]

def g102 : Edges 4 := [(2,1), (3,1)]

theorem boundg101 : Universal (edge g101) 6 :=
  LeafCertificates.relabel g101 g11 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg11) (by decide)

theorem boundg102 : Universal (edge g102) 4 :=
  LeafCertificates.relabel g102 g69 ([3, 0, 1, 2]).get true (by decide) (by decide) (by exact @boundg69) (by decide)

theorem boundg100 : Universal (edge g100) 8 :=
  combine_pieces g100 g101 g102 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg101) (by exact @boundg102) (by decide) (by decide)

def g98p1 : Rule (edge g98) :=
  labelled_rule g98 g3 g100 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg100) (by decide) (by decide)

theorem boundg98 : Universal (edge g98) 16 :=
  by_window ([g98p1] : List (Rule (edge g98))).get 16 0 8 (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 10 :=
  LeafCertificates.relabel g99 PortBatch.g546 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg546) (by decide)

theorem boundg97 : Universal (edge g97) 19 :=
  combine_pieces g97 g98 g99 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @boundg98) (by exact @boundg99) (by decide) (by decide)

noncomputable def site016043136v1 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,1,false,2,LeafCertificates.tail PortBatch.entry016043136.tree 1 false g97 19 2
    (by exact @PortBatch.case016043136) (by exact @boundg97) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g103 : Edges 15 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g104 : Edges 10 := [(1,0), (2,0), (2,3), (2,7), (3,4), (5,4), (6,4), (8,7), (9,7)]

def g105 : Edges 5 := [(0,1), (0,2), (0,3)]

def g106 : Edges 9 := [(1,0), (2,3), (4,3), (5,3), (7,6), (8,6)]

def g107 : Edges 5 := [(1,0), (3,2), (4,2)]

theorem boundg107 : Universal (edge g107) 5 :=
  LeafCertificates.relabel g107 g56 ([1, 0, 3, 2, 4]).get true (by decide) (by decide) (by exact @boundg56) (by decide)

theorem boundg106 : Universal (edge g106) 9 :=
  combine_pieces g106 g101 g107 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg101) (by exact @boundg107) (by decide) (by decide)

def g104p2 : Rule (edge g104) :=
  labelled_rule g104 g3 g106 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg106) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 18 :=
  by_window ([g104p2] : List (Rule (edge g104))).get 18 0 9 (by decide) (by decide)

theorem boundg105 : Universal (edge g105) 6 :=
  LeafCertificates.relabel g105 PortBatch.g446 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg446) (by decide)

theorem boundg103 : Universal (edge g103) 18 :=
  combine_pieces g103 g104 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @boundg104) (by exact @boundg105) (by decide) (by decide)

noncomputable def site016043136v2 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,2,true,0,LeafCertificates.tail PortBatch.entry016043136.tree 2 true g103 18 0
    (by exact @PortBatch.case016043136) (by exact @boundg103) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g108 : Edges 15 := [(1,0), (1,2), (6,2), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g109 : Edges 12 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,9), (5,6), (7,6), (8,6), (10,9), (11,9)]

def g110 : Edges 11 := [(1,0), (1,2), (3,2), (4,5), (6,5), (7,5), (9,8), (10,8)]

def g111 : Edges 7 := [(1,0), (1,2), (3,2), (5,4), (6,4)]

theorem boundg111 : Universal (edge g111) 7 :=
  LeafCertificates.relabel g111 g88 ([1, 0, 5, 6, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg88) (by decide)

theorem boundg110 : Universal (edge g110) 11 :=
  combine_pieces g110 g101 g111 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg101) (by exact @boundg111) (by decide) (by decide)

def g109p4 : Rule (edge g109) :=
  labelled_rule g109 g3 g110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg110) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 22 :=
  by_window ([g109p4] : List (Rule (edge g109))).get 22 0 11 (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 22 :=
  combine_pieces g108 g109 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg109) (by exact @boundg26) (by decide) (by decide)

noncomputable def site016043136v3 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,3,false,3,LeafCertificates.tail PortBatch.entry016043136.tree 3 false g108 22 3
    (by exact @PortBatch.case016043136) (by exact @boundg108) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g112 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g113 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,8), (9,8), (10,8)]

def g114 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2)]

theorem boundg114 : Universal (edge g114) 12 :=
  LeafCertificates.relabel g114 g63 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg63) (by decide)

theorem boundg113 : Universal (edge g113) 13 :=
  combine_pieces g113 g114 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg114) (by exact @boundg101) (by decide) (by decide)

noncomputable def a9roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a9 : PortOrder.Rule (edge g112) :=
  PortOrder.labelled g112 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g113 g24 g3) (PortOrder.four_bounds g3 g113 g24 g3 (by exact @boundg3) (by exact @boundg113) (by exact @boundg24) (by exact @boundg3))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g112.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g113 g24 g3) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g112))).get ([a9] : List (PortOrder.Rule (edge g112))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site016043136v4 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,4,true,12,LeafCertificates.tail PortBatch.entry016043136.tree 4 true g112 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg112) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043136v5 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,5,true,12,LeafCertificates.tail PortBatch.entry016043136.tree 5 true g112 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg112) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043136v6 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,6,true,12,LeafCertificates.tail PortBatch.entry016043136.tree 6 true g112 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg112) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g115 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g116 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,8), (9,8), (10,8)]

def g117 : Edges 7 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6)]

theorem boundg117 : Universal (edge g117) 12 :=
  LeafCertificates.relabel g117 PortBatch.g613 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg613) (by decide)

theorem boundg116 : Universal (edge g116) 13 :=
  combine_pieces g116 g117 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg117) (by exact @boundg101) (by decide) (by decide)

noncomputable def a10roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a10 : PortOrder.Rule (edge g115) :=
  PortOrder.labelled g115 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g116 g24 g3) (PortOrder.four_bounds g3 g116 g24 g3 (by exact @boundg3) (by exact @boundg116) (by exact @boundg24) (by exact @boundg3))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g115.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g116 g24 g3) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg115 : Universal (edge g115) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g115))).get ([a10] : List (PortOrder.Rule (edge g115))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site016043136v7 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,7,false,12,LeafCertificates.tail PortBatch.entry016043136.tree 7 false g115 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg115) (by decide) {7,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g118 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g119 : Edges 8 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2)]

def g120 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (6,4)]

theorem boundg119 : Universal (edge g119) 14 :=
  LeafCertificates.relabel g119 PortBatch.g21 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg21) (by decide)

theorem boundg120 : Universal (edge g120) 8 :=
  LeafCertificates.relabel g120 PortBatch.g655 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg655) (by decide)

theorem boundg118 : Universal (edge g118) 16 :=
  combine_pieces g118 g119 g120 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg119) (by exact @boundg120) (by decide) (by decide)

noncomputable def site016043136v8 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,8,false,0,LeafCertificates.tail PortBatch.entry016043136.tree 8 false g118 16 0
    (by exact @PortBatch.case016043136) (by exact @boundg118) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g121 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,12), (13,12), (14,12)]

def g122 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,10), (11,10), (12,10)]

noncomputable def middle2grade : Fin 13 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle2 : PortOrder.Middle (edge g122) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g122) middle2grade 24 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (10,8,true,0), (11,10,false,0), (12,10,false,0), (9,8,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g122) (edge g13) middle2grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g123 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (7,9), (10,9), (11,9)]

def g124 : Edges 7 := [(1,0), (2,0), (2,3), (2,4), (5,4), (6,4)]

theorem boundg124 : Universal (edge g124) 12 :=
  LeafCertificates.relabel g124 g114 ([1, 0, 2, 6, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg114) (by decide)

theorem boundg123 : Universal (edge g123) 13 :=
  combine_pieces g123 g124 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg124) (by exact @boundg105) (by decide) (by decide)

def g122p2 : Rule (edge g122) :=
  labelled_rule g122 g123 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg123) (by exact @boundg3) (by decide) (by decide)

def g125 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (10,9), (11,9)]

theorem boundg125 : Universal (edge g125) 14 :=
  combine_pieces g125 g119 g102 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    14 4 (by exact @boundg119) (by exact @boundg102) (by decide) (by decide)

def g122p8 : Rule (edge g122) :=
  labelled_rule g122 g3 g125 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg125) (by decide) (by decide)

theorem boundg122 : Universal (edge g122) 24 :=
  ScoreSeed.by_scores ([g122p2, g122p8] : List (Rule (edge g122))).get 24 11 13 (by decide) middle2

theorem boundg121 : Universal (edge g121) 24 :=
  combine_pieces g121 g122 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    24 2 (by exact @boundg122) (by exact @boundg24) (by decide) (by decide)

noncomputable def site016043136v10 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,10,true,6,LeafCertificates.tail PortBatch.entry016043136.tree 10 true g121 24 6
    (by exact @PortBatch.case016043136) (by exact @boundg121) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g126 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,12), (9,10), (11,10), (13,12), (14,12)]

noncomputable def middle3grade : Fin 15 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle3 : PortOrder.Middle (edge g126) 28 13 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g126) middle3grade 28 13 14 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (12,8,true,0), (10,9,true,0), (13,12,false,0), (14,12,false,0), (11,10,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g126) (edge g13) middle3grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g127 : Edges 14 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (7,11), (8,9), (10,9), (12,11), (13,11)]

def g128 : Edges 9 := [(1,0), (2,0), (2,3), (2,6), (3,4), (5,4), (7,6), (8,6)]

def g129 : Edges 8 := [(1,0), (2,0), (2,3), (3,4), (5,4)]

def g130 : Edges 6 := [(1,0), (2,0), (2,3), (3,4), (5,4)]

def g131 : Edges 5 := [(1,2), (2,3), (4,3)]

theorem boundg131 : Universal (edge g131) 5 :=
  LeafCertificates.relabel g131 PortBatch.g518 ([4, 3, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortBatch.boundg518) (by decide)

def g130p0 : Rule (edge g130) :=
  labelled_rule g130 g131 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg131) (by exact @boundg3) (by decide) (by decide)

def g130p3 : Rule (edge g130) :=
  labelled_rule g130 g92 g45 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg92) (by exact @boundg45) (by decide) (by decide)

theorem boundg130 : Universal (edge g130) 8 :=
  by_window ([g130p0, g130p3] : List (Rule (edge g130))).get 8 4 0 (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 8 :=
  combine_pieces g129 g130 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    8 2 (by exact @boundg130) (by exact @boundg24) (by decide) (by decide)

def g128p6 : Rule (edge g128) :=
  labelled_rule g128 g129 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7]).get
    8 0 (by exact @boundg129) (by exact @boundg3) (by decide) (by decide)

noncomputable def a11roles : Fin 9 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 5 0 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩]).get

noncomputable def a11 : PortOrder.Rule (edge g128) :=
  PortOrder.labelled g128 (PortOrder.four 0 5 0 2) (PortOrder.four 0 5 0 2) (PortOrder.four 0 5 0 7)
    (PortOrder.forests g3 g107 g3 g45) (PortOrder.four_bounds g3 g107 g3 g45 (by exact @boundg3) (by exact @boundg107) (by exact @boundg3) (by exact @boundg45))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g128.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g107 g3 g45) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg128 : Universal (edge g128) 15 :=
  PortOrder.by_crossing ([g128p6] : List (Rule (edge g128))).get ([a11] : List (PortOrder.Rule (edge g128))).get 15 7 (by decide) (by decide) (by decide)

theorem boundg127 : Universal (edge g127) 15 :=
  combine_pieces g127 g128 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @boundg128) (by exact @boundg105) (by decide) (by decide)

def g126p2 : Rule (edge g126) :=
  labelled_rule g126 g127 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @boundg127) (by exact @boundg3) (by decide) (by decide)

def g132 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (12,11), (13,11)]

def g133 : Edges 6 := [(0,1), (2,1), (4,3), (5,3)]

theorem boundg133 : Universal (edge g133) 7 :=
  LeafCertificates.relabel g133 PortBatch.g870 ([4, 0, 5, 1, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg870) (by decide)

theorem boundg132 : Universal (edge g132) 15 :=
  combine_pieces g132 g119 g133 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg119) (by exact @boundg133) (by decide) (by decide)

def g126p8 : Rule (edge g126) :=
  labelled_rule g126 g3 g132 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg132) (by decide) (by decide)

theorem boundg126 : Universal (edge g126) 28 :=
  ScoreSeed.by_scores ([g126p2, g126p8] : List (Rule (edge g126))).get 28 13 14 (by decide) middle3

noncomputable def site016043136v11 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,11,false,12,LeafCertificates.tail PortBatch.entry016043136.tree 11 false g126 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg126) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043136v12 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,12,false,12,LeafCertificates.tail PortBatch.entry016043136.tree 12 false g126 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg126) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g134 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (9,10), (11,10), (12,10)]

def g135 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (9,10), (11,10), (12,10)]

def g136 : Edges 8 := [(1,0), (3,0), (3,4), (4,5), (6,5), (7,5)]

def g137 : Edges 7 := [(1,0), (2,0), (2,3), (3,4), (5,4), (6,4)]

def g138 : Edges 6 := [(1,0), (2,3), (4,3), (5,3)]

theorem boundg138 : Universal (edge g138) 6 :=
  LeafCertificates.relabel g138 PortPilot.g39 ([5, 0, 2, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg39) (by decide)

def g137p2 : Rule (edge g137) :=
  labelled_rule g137 g3 g138 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg138) (by decide) (by decide)

def g137p3 : Rule (edge g137) :=
  labelled_rule g137 g92 g92 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    4 4 (by exact @boundg92) (by exact @boundg92) (by decide) (by decide)

theorem boundg137 : Universal (edge g137) 10 :=
  by_window ([g137p2, g137p3] : List (Rule (edge g137))).get 10 0 4 (by decide) (by decide)

theorem boundg136 : Universal (edge g136) 10 :=
  combine_pieces g136 g137 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg137) (by exact @boundg13) (by decide) (by decide)

noncomputable def a12roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 8 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a12 : PortOrder.Rule (edge g135) :=
  PortOrder.labelled g135 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 10 0) (PortOrder.four 0 11 10 0)
    (PortOrder.forests g3 g26 g136 g3) (PortOrder.four_bounds g3 g26 g136 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg136) (by exact @boundg3))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g135.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g136 g3) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg135 : Universal (edge g135) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge g135))).get ([a12] : List (PortOrder.Rule (edge g135))).get 24 12 (by decide) (by decide) (by decide)

theorem boundg134 : Universal (edge g134) 24 :=
  combine_pieces g134 g135 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg135) (by exact @boundg24) (by decide) (by decide)

noncomputable def site016043136v13 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,13,true,6,LeafCertificates.tail PortBatch.entry016043136.tree 13 true g134 24 6
    (by exact @PortBatch.case016043136) (by exact @boundg134) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g139 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13)]

def g140 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,9), (10,9), (11,9), (13,12)]

def g141 : Edges 6 := [(0,1), (2,1), (3,1), (5,4)]

theorem boundg141 : Universal (edge g141) 6 :=
  LeafCertificates.relabel g141 g138 ([2, 3, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @boundg138) (by decide)

theorem boundg140 : Universal (edge g140) 14 :=
  combine_pieces g140 g119 g141 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 6 (by exact @boundg119) (by exact @boundg141) (by decide) (by decide)

def g139p8 : Rule (edge g139) :=
  labelled_rule g139 g3 g140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg140) (by decide) (by decide)

theorem boundg139 : Universal (edge g139) 28 :=
  by_window ([g139p8] : List (Rule (edge g139))).get 28 0 14 (by decide) (by decide)

noncomputable def site016043136v14 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,14,false,12,LeafCertificates.tail PortBatch.entry016043136.tree 14 false g139 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg139) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043136v15 : LeafCertificates.Entry :=
  ⟨"c16-016043136",PortBatch.entry016043136.tree,15,false,12,LeafCertificates.tail PortBatch.entry016043136.tree 15 false g139 28 12
    (by exact @PortBatch.case016043136) (by exact @boundg139) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g142 : Edges 15 := [(0,1), (2,1), (2,3), (2,4), (2,5), (6,1), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g143 : Edges 8 := [(0,1), (0,5), (2,1), (2,3), (2,4), (6,5), (7,5)]

theorem boundg143 : Universal (edge g143) 14 :=
  LeafCertificates.relabel g143 PortBatch.g654 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg654) (by decide)

theorem boundg142 : Universal (edge g142) 20 :=
  combine_pieces g142 g143 g95 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @boundg143) (by exact @boundg95) (by decide) (by decide)

noncomputable def site016043139v0 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,0,true,3,LeafCertificates.tail PortBatch.entry016043139.tree 0 true g142 20 3
    (by exact @PortBatch.case016043139) (by exact @boundg142) (by decide) {0,1,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g144 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (6,1), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g145 : Edges 9 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,6), (8,6)]

def g146 : Edges 8 := [(2,1), (2,3), (2,4), (6,5), (7,5)]

theorem boundg146 : Universal (edge g146) 8 :=
  combine_pieces g146 g11 g102 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3]).get
    6 4 (by exact @boundg11) (by exact @boundg102) (by decide) (by decide)

def g145p1 : Rule (edge g145) :=
  labelled_rule g145 g3 g146 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg146) (by decide) (by decide)

theorem boundg145 : Universal (edge g145) 16 :=
  by_window ([g145p1] : List (Rule (edge g145))).get 16 0 8 (by decide) (by decide)

theorem boundg144 : Universal (edge g144) 19 :=
  combine_pieces g144 g145 g99 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 10 (by exact @boundg145) (by exact @boundg99) (by decide) (by decide)

noncomputable def site016043139v1 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,1,false,2,LeafCertificates.tail PortBatch.entry016043139.tree 1 false g144 19 2
    (by exact @PortBatch.case016043139) (by exact @boundg144) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g147 : Edges 15 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g148 : Edges 10 := [(1,0), (2,0), (2,3), (2,7), (4,3), (4,5), (4,6), (8,7), (9,7)]

def g149 : Edges 9 := [(1,0), (3,2), (3,4), (3,5), (7,6), (8,6)]

theorem boundg149 : Universal (edge g149) 9 :=
  combine_pieces g149 g11 g107 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg11) (by exact @boundg107) (by decide) (by decide)

def g148p2 : Rule (edge g148) :=
  labelled_rule g148 g3 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg149) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 18 :=
  by_window ([g148p2] : List (Rule (edge g148))).get 18 0 9 (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 18 :=
  combine_pieces g147 g148 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @boundg148) (by exact @boundg105) (by decide) (by decide)

noncomputable def site016043139v2 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,2,true,0,LeafCertificates.tail PortBatch.entry016043139.tree 2 true g147 18 0
    (by exact @PortBatch.case016043139) (by exact @boundg147) (by decide) {2,1,3,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g150 : Edges 15 := [(1,0), (1,2), (6,2), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g151 : Edges 12 := [(1,0), (1,2), (3,2), (4,0), (4,5), (4,9), (6,5), (6,7), (6,8), (10,9), (11,9)]

def g152 : Edges 11 := [(1,0), (1,2), (3,2), (5,4), (5,6), (5,7), (9,8), (10,8)]

theorem boundg152 : Universal (edge g152) 11 :=
  combine_pieces g152 g11 g111 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4, .inr 5, .inr 6]).get
    6 7 (by exact @boundg11) (by exact @boundg111) (by decide) (by decide)

def g151p4 : Rule (edge g151) :=
  labelled_rule g151 g3 g152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg152) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 22 :=
  by_window ([g151p4] : List (Rule (edge g151))).get 22 0 11 (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 22 :=
  combine_pieces g150 g151 g26 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg151) (by exact @boundg26) (by decide) (by decide)

noncomputable def site016043139v3 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,3,false,3,LeafCertificates.tail PortBatch.entry016043139.tree 3 false g150 22 3
    (by exact @PortBatch.case016043139) (by exact @boundg150) (by decide) {3,2,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g153 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g154 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (6,2), (8,7), (8,9), (8,10)]

theorem boundg154 : Universal (edge g154) 13 :=
  combine_pieces g154 g114 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg114) (by exact @boundg11) (by decide) (by decide)

noncomputable def a13roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a13 : PortOrder.Rule (edge g153) :=
  PortOrder.labelled g153 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g154 g24 g3) (PortOrder.four_bounds g3 g154 g24 g3 (by exact @boundg3) (by exact @boundg154) (by exact @boundg24) (by exact @boundg3))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g153.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g154 g24 g3) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg153 : Universal (edge g153) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g153))).get ([a13] : List (PortOrder.Rule (edge g153))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site016043139v4 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,4,true,12,LeafCertificates.tail PortBatch.entry016043139.tree 4 true g153 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg153) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043139v5 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,5,true,12,LeafCertificates.tail PortBatch.entry016043139.tree 5 true g153 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg153) (by decide) {5,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043139v6 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,6,true,12,LeafCertificates.tail PortBatch.entry016043139.tree 6 true g153 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg153) (by decide) {6,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g155 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g156 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (8,7), (8,9), (8,10)]

theorem boundg156 : Universal (edge g156) 13 :=
  combine_pieces g156 g117 g11 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg117) (by exact @boundg11) (by decide) (by decide)

noncomputable def a14roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def a14 : PortOrder.Rule (edge g155) :=
  PortOrder.labelled g155 (PortOrder.four 0 11 2 0) (PortOrder.four 0 13 2 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g3 g156 g24 g3) (PortOrder.four_bounds g3 g156 g24 g3 (by exact @boundg3) (by exact @boundg156) (by exact @boundg24) (by exact @boundg3))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g155.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g156 g24 g3) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg155 : Universal (edge g155) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g155))).get ([a14] : List (PortOrder.Rule (edge g155))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site016043139v7 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,7,false,12,LeafCertificates.tail PortBatch.entry016043139.tree 7 false g155 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg155) (by decide) {7,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g157 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g158 : Edges 7 := [(1,0), (1,2), (1,3), (5,4), (6,4)]

theorem boundg158 : Universal (edge g158) 8 :=
  LeafCertificates.relabel g158 PortBatch.g652 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg652) (by decide)

theorem boundg157 : Universal (edge g157) 16 :=
  combine_pieces g157 g119 g158 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    14 8 (by exact @boundg119) (by exact @boundg158) (by decide) (by decide)

noncomputable def site016043139v8 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,8,false,0,LeafCertificates.tail PortBatch.entry016043139.tree 8 false g157 16 0
    (by exact @PortBatch.case016043139) (by exact @boundg157) (by decide) {8,0,9,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g159 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,12), (9,10), (9,11), (13,12), (14,12)]

def g160 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (11,9)]

def g161 : Edges 7 := [(1,0), (3,0), (3,4), (5,4), (6,4)]

theorem boundg161 : Universal (edge g161) 10 :=
  combine_pieces g161 g51 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 1 (by exact @boundg51) (by exact @boundg13) (by decide) (by decide)

noncomputable def a15roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

noncomputable def a15 : PortOrder.Rule (edge g160) :=
  PortOrder.labelled g160 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests g3 g26 g161 g3) (PortOrder.four_bounds g3 g26 g161 g3 (by exact @boundg3) (by exact @boundg26) (by exact @boundg161) (by exact @boundg3))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g160.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g26 g161 g3) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg160 : Universal (edge g160) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g160))).get ([a15] : List (PortOrder.Rule (edge g160))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 22 :=
  combine_pieces g159 g160 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg160) (by exact @boundg52) (by decide) (by decide)

noncomputable def site016043139v9 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,9,true,5,LeafCertificates.tail PortBatch.entry016043139.tree 9 true g159 22 5
    (by exact @PortBatch.case016043139) (by exact @boundg159) (by decide) {9,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043139v10 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,10,false,6,LeafCertificates.tail PortBatch.entry016043139.tree 10 false g121 24 6
    (by exact @PortBatch.case016043139) (by exact @boundg121) (by decide) {10,9,11,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g162 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,12), (10,9), (10,11), (13,12), (14,12)]

noncomputable def middle4grade : Fin 15 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle4 : PortOrder.Middle (edge g162) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g162) middle4grade 28 12 14 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (12,8,true,0), (10,9,false,0), (13,12,false,0), (11,10,true,0), (14,12,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g162) (edge g13) middle4grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g163 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (12,11), (13,11)]

def g164 : Edges 6 := [(1,0), (1,2), (4,3), (5,3)]

theorem boundg164 : Universal (edge g164) 7 :=
  combine_pieces g164 g23 g92 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]).get
    4 4 (by exact @boundg23) (by exact @boundg92) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 15 :=
  combine_pieces g163 g119 g164 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 7 (by exact @boundg119) (by exact @boundg164) (by decide) (by decide)

def g162p8 : Rule (edge g162) :=
  labelled_rule g162 g3 g163 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg163) (by decide) (by decide)

def g165 : Edges 14 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (7,11), (9,8), (9,10), (12,11), (13,11)]

def g166 : Edges 9 := [(1,0), (2,0), (2,3), (2,6), (4,3), (4,5), (7,6), (8,6)]

def g167 : Edges 8 := [(1,0), (3,2), (3,4), (6,5), (7,5)]

theorem boundg167 : Universal (edge g167) 8 :=
  combine_pieces g167 g23 g107 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inr 2, .inr 3, .inr 4]).get
    4 5 (by exact @boundg23) (by exact @boundg107) (by decide) (by decide)

def g166p2 : Rule (edge g166) :=
  labelled_rule g166 g3 g167 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg167) (by decide) (by decide)

theorem boundg166 : Universal (edge g166) 16 :=
  by_window ([g166p2] : List (Rule (edge g166))).get 16 0 8 (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 16 :=
  combine_pieces g165 g166 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @boundg166) (by exact @boundg105) (by decide) (by decide)

def g162p2 : Rule (edge g162) :=
  labelled_rule g162 g165 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg165) (by exact @boundg3) (by decide) (by decide)

theorem boundg162 : Universal (edge g162) 28 :=
  ScoreSeed.by_scores ([g162p8, g162p2] : List (Rule (edge g162))).get 28 12 14 (by decide) middle4

noncomputable def site016043139v11 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,11,true,12,LeafCertificates.tail PortBatch.entry016043139.tree 11 true g162 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg162) (by decide) {11,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043139v12 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,12,true,12,LeafCertificates.tail PortBatch.entry016043139.tree 12 true g162 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg162) (by decide) {12,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g168 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (10,11), (10,12)]

def g169 : Edges 13 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (10,9), (10,11), (10,12)]

noncomputable def middle5grade : Fin 13 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle5 : PortOrder.Middle (edge g169) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g169) middle5grade 24 11 13 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (9,8,true,0), (10,9,false,0), (11,10,true,0), (12,10,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g169) (edge g13) middle5grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g170 : Edges 12 := [(1,0), (2,3), (2,4), (2,5), (7,0), (7,8), (9,8), (9,10), (9,11)]

def g171 : Edges 7 := [(1,0), (2,0), (2,3), (4,3), (4,5), (4,6)]

def g172 : Edges 6 := [(1,0), (3,2), (3,4), (3,5)]

theorem boundg172 : Universal (edge g172) 6 :=
  LeafCertificates.relabel g172 g141 ([5, 4, 0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg141) (by decide)

def g171p2 : Rule (edge g171) :=
  labelled_rule g171 g3 g172 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg172) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 12 :=
  by_window ([g171p2] : List (Rule (edge g171))).get 12 0 6 (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 13 :=
  combine_pieces g170 g171 g105 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg171) (by exact @boundg105) (by decide) (by decide)

def g169p2 : Rule (edge g169) :=
  labelled_rule g169 g170 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg170) (by exact @boundg3) (by decide) (by decide)

def g173 : Edges 12 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11)]

theorem boundg173 : Universal (edge g173) 14 :=
  LeafCertificates.relabel g173 PortBatch.g28 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg28) (by decide)

def g169p8 : Rule (edge g169) :=
  labelled_rule g169 g3 g173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg173) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 24 :=
  ScoreSeed.by_scores ([g169p2, g169p8] : List (Rule (edge g169))).get 24 11 13 (by decide) middle5

theorem boundg168 : Universal (edge g168) 24 :=
  combine_pieces g168 g169 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1]).get
    24 2 (by exact @boundg169) (by exact @boundg24) (by decide) (by decide)

noncomputable def site016043139v13 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,13,true,6,LeafCertificates.tail PortBatch.entry016043139.tree 13 true g168 24 6
    (by exact @PortBatch.case016043139) (by exact @boundg168) (by decide) {13,8,14,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g174 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (8,0), (8,9), (8,13), (10,9), (10,11), (10,12), (14,13)]

def g175 : Edges 14 := [(1,0), (1,2), (3,2), (3,4), (3,5), (3,6), (7,2), (9,8), (9,10), (9,11), (13,12)]

def g176 : Edges 6 := [(1,0), (1,2), (1,3), (5,4)]

theorem boundg176 : Universal (edge g176) 6 :=
  LeafCertificates.relabel g176 g172 ([2, 3, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @boundg172) (by decide)

theorem boundg175 : Universal (edge g175) 14 :=
  combine_pieces g175 g119 g176 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 6 (by exact @boundg119) (by exact @boundg176) (by decide) (by decide)

def g174p8 : Rule (edge g174) :=
  labelled_rule g174 g3 g175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg175) (by decide) (by decide)

theorem boundg174 : Universal (edge g174) 28 :=
  by_window ([g174p8] : List (Rule (edge g174))).get 28 0 14 (by decide) (by decide)

noncomputable def site016043139v14 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,14,false,12,LeafCertificates.tail PortBatch.entry016043139.tree 14 false g174 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg174) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site016043139v15 : LeafCertificates.Entry :=
  ⟨"c16-016043139",PortBatch.entry016043139.tree,15,false,12,LeafCertificates.tail PortBatch.entry016043139.tree 15 false g174 28 12
    (by exact @PortBatch.case016043139) (by exact @boundg174) (by decide) {15,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites

import Sumner_PureSites02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g177 : Edges 15 := [(0,1), (2,1), (2,3), (4,1), (5,6), (7,6), (7,8), (9,6), (10,11), (12,11), (12,13), (14,11)]

def g178 : Edges 10 := [(0,1), (2,1), (2,3), (4,1), (5,6), (7,6), (7,8), (9,6)]

theorem boundg178 : Universal (edge g178) 13 :=
  LeafCertificates.relabel g178 PortBatch.g32 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg32) (by decide)

theorem boundg177 : Universal (edge g177) 18 :=
  combine_pieces g177 g2 g178 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 13 (by exact @boundg2) (by exact @boundg178) (by decide) (by decide)

noncomputable def site025938378v0 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,0,true,0,LeafCertificates.tail PortBatch.entry025938378.tree 0 true g177 18 0
    (by exact @PortBatch.case025938378) (by exact @boundg177) (by decide) {0,1,6,11}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g179 : Edges 15 := [(2,1), (2,3), (4,1), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g180 : Edges 11 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7)]

def g181 : Edges 10 := [(2,1), (2,3), (4,1), (5,0), (5,6), (7,6), (7,8), (9,6)]

theorem boundg181 : Universal (edge g181) 10 :=
  combine_pieces g181 g9 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg9) (by exact @boundg14) (by decide) (by decide)

def g180p1 : Rule (edge g180) :=
  labelled_rule g180 g3 g181 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg181) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 20 :=
  by_window ([g180p1] : List (Rule (edge g180))).get 20 0 10 (by decide) (by decide)

theorem boundg179 : Universal (edge g179) 20 :=
  combine_pieces g179 g180 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 4 (by exact @boundg180) (by exact @boundg14) (by decide) (by decide)

noncomputable def site025938378v1 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,1,false,3,LeafCertificates.tail PortBatch.entry025938378.tree 1 false g179 20 3
    (by exact @PortBatch.case025938378) (by exact @boundg179) (by decide) {1,0,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g182 : Edges 15 := [(1,0), (2,3), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g183 : Edges 12 := [(1,0), (2,0), (2,3), (4,3), (4,5), (6,3), (7,0), (7,8), (9,8), (9,10), (11,8)]

def g184 : Edges 6 := [(1,2), (3,2), (3,4), (5,2)]

theorem boundg184 : Universal (edge g184) 8 :=
  combine_pieces g184 g2 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg2) (by exact @boundg13) (by decide) (by decide)

noncomputable def a16roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 6 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 6)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(1 : Fin 6)⟩, .inr ⟨(true,false),(2 : Fin 6)⟩, .inr ⟨(true,false),(3 : Fin 6)⟩, .inr ⟨(true,false),(4 : Fin 6)⟩, .inr ⟨(true,false),(5 : Fin 6)⟩]).get

noncomputable def a16 : PortOrder.Rule (edge g183) :=
  PortOrder.labelled g183 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests g3 g14 g184 g3) (PortOrder.four_bounds g3 g14 g184 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg184) (by exact @boundg3))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g183.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g184 g3) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg183 : Universal (edge g183) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge g183))).get ([a16] : List (PortOrder.Rule (edge g183))).get 22 11 (by decide) (by decide) (by decide)

theorem boundg182 : Universal (edge g182) 22 :=
  combine_pieces g182 g183 g44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg183) (by exact @boundg44) (by decide) (by decide)

noncomputable def site025938378v2 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,2,true,4,LeafCertificates.tail PortBatch.entry025938378.tree 2 true g182 22 4
    (by exact @PortBatch.case025938378) (by exact @boundg182) (by decide) {2,1,3,5}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g185 : Edges 15 := [(1,0), (1,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g186 : Edges 14 := [(1,0), (1,2), (3,2), (4,0), (4,5), (6,5), (6,7), (8,5), (9,0), (9,10), (11,10), (11,12), (13,10)]

def g187 : Edges 8 := [(0,1), (2,1), (3,4), (5,4), (5,6), (7,4)]

theorem boundg187 : Universal (edge g187) 9 :=
  LeafCertificates.relabel g187 PortBatch.g548 ([2, 1, 3, 6, 5, 4, 0, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg548) (by decide)

noncomputable def a17roles : Fin 14 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 8 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

noncomputable def a17 : PortOrder.Rule (edge g186) :=
  PortOrder.labelled g186 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g3 g14 g187 g3) (PortOrder.four_bounds g3 g14 g187 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg187) (by exact @boundg3))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g186.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g187 g3) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g186))).get ([a17] : List (PortOrder.Rule (edge g186))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 26 :=
  combine_pieces g185 g186 g13 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    26 1 (by exact @boundg186) (by exact @boundg13) (by decide) (by decide)

noncomputable def site025938378v3 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,3,false,9,LeafCertificates.tail PortBatch.entry025938378.tree 3 false g185 26 9
    (by exact @PortBatch.case025938378) (by exact @boundg185) (by decide) {3,2,4}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g188 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g189 : Edges 9 := [(0,1), (2,1), (3,1), (4,5), (6,5), (6,7), (8,5)]

theorem boundg189 : Universal (edge g189) 11 :=
  combine_pieces g189 g2 g101 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg2) (by exact @boundg101) (by decide) (by decide)

noncomputable def a18roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 4 9 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 9)⟩, .inr ⟨(true,false),(1 : Fin 9)⟩, .inr ⟨(true,false),(2 : Fin 9)⟩, .inr ⟨(true,false),(3 : Fin 9)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 4)⟩, .inr ⟨(false,true),(1 : Fin 4)⟩, .inr ⟨(false,true),(2 : Fin 4)⟩, .inr ⟨(false,true),(3 : Fin 4)⟩, .inr ⟨(true,false),(4 : Fin 9)⟩, .inr ⟨(true,false),(5 : Fin 9)⟩, .inr ⟨(true,false),(6 : Fin 9)⟩, .inr ⟨(true,false),(7 : Fin 9)⟩, .inr ⟨(true,false),(8 : Fin 9)⟩]).get

noncomputable def a18 : PortOrder.Rule (edge g188) :=
  PortOrder.labelled g188 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests g3 g14 g189 g3) (PortOrder.four_bounds g3 g14 g189 g3 (by exact @boundg3) (by exact @boundg14) (by exact @boundg189) (by exact @boundg3))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g188.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g3 g14 g189 g3) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g188))).get ([a18] : List (PortOrder.Rule (edge g188))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def site025938378v4 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,4,true,12,LeafCertificates.tail PortBatch.entry025938378.tree 4 true g188 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg188) (by decide) {4,3}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g190 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,0), (5,6), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

def g191 : Edges 14 := [(0,1), (2,1), (2,3), (4,5), (6,5), (6,7), (8,5), (9,10), (11,10), (11,12), (13,10)]

def g192 : Edges 9 := [(0,1), (2,1), (2,3), (4,5), (6,5), (6,7), (8,5)]

def g193 : Edges 4 := [(0,1), (2,1), (2,3)]

theorem boundg193 : Universal (edge g193) 4 :=
  LeafCertificates.relabel g193 g48 ([3, 2, 1, 0]).get false (by decide) (by decide) (by exact @boundg48) (by decide)

theorem boundg192 : Universal (edge g192) 9 :=
  combine_pieces g192 g2 g193 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 4 (by exact @boundg2) (by exact @boundg193) (by decide) (by decide)

theorem boundg191 : Universal (edge g191) 14 :=
  combine_pieces g191 g2 g192 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 9 (by exact @boundg2) (by exact @boundg192) (by decide) (by decide)

def g190p0 : Rule (edge g190) :=
  labelled_rule g190 g191 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg191) (by exact @boundg3) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 28 :=
  by_window ([g190p0] : List (Rule (edge g190))).get 28 14 0 (by decide) (by decide)

noncomputable def site025938378v5 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,5,false,12,LeafCertificates.tail PortBatch.entry025938378.tree 5 false g190 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg190) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g194 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (7,6), (7,8), (9,6), (10,0), (10,11), (12,11), (12,13), (14,11)]

theorem boundg194 : Universal (edge g194) 20 :=
  LeafCertificates.relabel g194 g179 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg179) (by decide)

noncomputable def site025938378v6 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,6,false,3,LeafCertificates.tail PortBatch.entry025938378.tree 6 false g194 20 3
    (by exact @PortBatch.case025938378) (by exact @boundg194) (by decide) {6,0,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g195 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (7,8), (10,0), (10,11), (12,11), (12,13), (14,11)]

theorem boundg195 : Universal (edge g195) 22 :=
  LeafCertificates.relabel g195 g182 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg182) (by decide)

noncomputable def site025938378v7 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,7,true,4,LeafCertificates.tail PortBatch.entry025938378.tree 7 true g195 22 4
    (by exact @PortBatch.case025938378) (by exact @boundg195) (by decide) {7,6,8,10}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g196 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (9,7), (10,0), (10,11), (12,11), (12,13), (14,11)]

theorem boundg196 : Universal (edge g196) 26 :=
  LeafCertificates.relabel g196 g185 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg185) (by decide)

noncomputable def site025938378v8 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,8,false,9,LeafCertificates.tail PortBatch.entry025938378.tree 8 false g196 26 9
    (by exact @PortBatch.case025938378) (by exact @boundg196) (by decide) {8,7,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g197 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (9,7), (10,0), (10,11), (12,11), (12,13), (14,11)]

theorem boundg197 : Universal (edge g197) 28 :=
  LeafCertificates.relabel g197 g188 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg188) (by decide)

noncomputable def site025938378v9 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,9,true,12,LeafCertificates.tail PortBatch.entry025938378.tree 9 true g197 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg197) (by decide) {9,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g198 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,0), (10,11), (12,11), (12,13), (14,11)]

theorem boundg198 : Universal (edge g198) 28 :=
  LeafCertificates.relabel g198 g190 ([0, 5, 6, 7, 8, 9, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @boundg190) (by decide)

noncomputable def site025938378v10 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,10,false,12,LeafCertificates.tail PortBatch.entry025938378.tree 10 false g198 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg198) (by decide) {10,7}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g199 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (12,11), (12,13), (14,11)]

theorem boundg199 : Universal (edge g199) 20 :=
  LeafCertificates.relabel g199 g194 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg194) (by decide)

noncomputable def site025938378v11 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,11,false,3,LeafCertificates.tail PortBatch.entry025938378.tree 11 false g199 20 3
    (by exact @PortBatch.case025938378) (by exact @boundg199) (by decide) {11,0,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g200 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (12,13)]

theorem boundg200 : Universal (edge g200) 22 :=
  LeafCertificates.relabel g200 g195 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg195) (by decide)

noncomputable def site025938378v12 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,12,true,4,LeafCertificates.tail PortBatch.entry025938378.tree 12 true g200 22 4
    (by exact @PortBatch.case025938378) (by exact @boundg200) (by decide) {12,11,13,15}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g201 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (14,12)]

theorem boundg201 : Universal (edge g201) 26 :=
  LeafCertificates.relabel g201 g196 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg196) (by decide)

noncomputable def site025938378v13 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,13,false,9,LeafCertificates.tail PortBatch.entry025938378.tree 13 false g201 26 9
    (by exact @PortBatch.case025938378) (by exact @boundg201) (by decide) {13,12,14}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g202 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (14,12)]

theorem boundg202 : Universal (edge g202) 28 :=
  LeafCertificates.relabel g202 g197 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg197) (by decide)

noncomputable def site025938378v14 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,14,true,12,LeafCertificates.tail PortBatch.entry025938378.tree 14 true g202 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg202) (by decide) {14,13}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g203 : Edges 15 := [(1,0), (1,2), (3,2), (3,4), (5,2), (6,0), (6,7), (8,7), (8,9), (10,7), (11,0), (11,12), (13,12), (13,14)]

theorem boundg203 : Universal (edge g203) 28 :=
  LeafCertificates.relabel g203 g198 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @boundg198) (by decide)

noncomputable def site025938378v15 : LeafCertificates.Entry :=
  ⟨"c16-025938378",PortBatch.entry025938378.tree,15,false,12,LeafCertificates.tail PortBatch.entry025938378.tree 15 false g203 28 12
    (by exact @PortBatch.case025938378) (by exact @boundg203) (by decide) {15,12}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g204 : Edges 15 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

theorem boundg204 : Universal (edge g204) 15 :=
  LeafCertificates.relabel g204 PortBatch.g35 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg35) (by decide)

noncomputable def site028385210v2 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,2,false,0,LeafCertificates.tail PortBatch.entry028385210.tree 2 false g204 15 0
    (by exact @PortBatch.case028385210) (by exact @boundg204) (by decide) {2,1,3,4,5,6}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g205 : Edges 15 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

theorem boundg205 : Universal (edge g205) 25 :=
  LeafCertificates.relabel g205 PortPilot.g113 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortPilot.boundg113) (by decide)

noncomputable def site028385210v3 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,3,true,9,LeafCertificates.tail PortBatch.entry028385210.tree 3 true g205 25 9
    (by exact @PortBatch.case028385210) (by exact @boundg205) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385210v4 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,4,true,9,LeafCertificates.tail PortBatch.entry028385210.tree 4 true g205 25 9
    (by exact @PortBatch.case028385210) (by exact @boundg205) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385210v5 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,5,true,9,LeafCertificates.tail PortBatch.entry028385210.tree 5 true g205 25 9
    (by exact @PortBatch.case028385210) (by exact @boundg205) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385210v6 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,6,true,9,LeafCertificates.tail PortBatch.entry028385210.tree 6 true g205 25 9
    (by exact @PortBatch.case028385210) (by exact @boundg205) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g206 : Edges 15 := [(0,1), (0,7), (2,1), (2,3), (2,4), (2,5), (2,6), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8), (14,0)]

noncomputable def middle6grade : Fin 15 → ℕ := ([0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle6 : PortOrder.Middle (edge g206) 25 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g206) middle6grade 25 10 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,2,true,0), (13,7,true,0), (14,0,false,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g206) (edge g13) middle6grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g207 : Edges 14 := [(0,1), (0,6), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g208 : Edges 10 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3), (9,0)]

theorem boundg208 : Universal (edge g208) 14 :=
  LeafCertificates.relabel g208 PortPilot.g49 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg49) (by decide)

theorem boundg207 : Universal (edge g207) 14 :=
  combine_pieces g207 g208 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg208) (by exact @boundg6) (by decide) (by decide)

def g206p2 : Rule (edge g206) :=
  labelled_rule g206 g3 g207 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg207) (by decide) (by decide)

def g209 : Edges 13 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,8), (7,9), (7,10), (11,7), (12,0)]

def g210 : Edges 8 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6), (7,0)]

def g211 : Edges 5 := [(0,1), (0,2), (0,3), (4,0)]

noncomputable def middle7grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle7 : PortOrder.Middle (edge g210) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g210) middle7grade 13 5 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g210) (edge g13) middle7grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g212 : Edges 7 := [(0,1), (6,0)]

theorem boundg212 : Universal (edge g212) 7 :=
  LeafCertificates.relabel g212 PortBatch.g904 ([0, 5, 1, 2, 3, 4, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg904) (by decide)

def g210p2 : Rule (edge g210) :=
  labelled_rule g210 g3 g212 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg212) (by decide) (by decide)

def g213 : Edges 7 := [(1,2), (1,3), (1,4), (1,5), (6,0)]

theorem boundg213 : Universal (edge g213) 8 :=
  LeafCertificates.relabel g213 PortBatch.g130 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg130) (by decide)

def g210p1 : Rule (edge g210) :=
  labelled_rule g210 g213 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @boundg213) (by exact @boundg3) (by decide) (by decide)

theorem boundg210 : Universal (edge g210) 13 :=
  ScoreSeed.by_scores ([g210p2, g210p1] : List (Rule (edge g210))).get 13 5 6 (by decide) middle7

theorem boundg211 : Universal (edge g211) 7 :=
  LeafCertificates.relabel g211 PortPilot.g3 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg3) (by decide)

theorem boundg209 : Universal (edge g209) 15 :=
  combine_pieces g209 g210 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    13 7 (by exact @boundg210) (by exact @boundg211) (by decide) (by decide)

def g206p7 : Rule (edge g206) :=
  labelled_rule g206 g209 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg209) (by exact @boundg13) (by decide) (by decide)

def g214 : Edges 14 := [(0,6), (1,2), (1,3), (1,4), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7), (13,0)]

def g215 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2), (8,0)]

def g216 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]

theorem boundg215 : Universal (edge g215) 12 :=
  LeafCertificates.relabel g215 PortPilot.g8 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg8) (by decide)

theorem boundg216 : Universal (edge g216) 8 :=
  LeafCertificates.relabel g216 g87 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg87) (by decide)

theorem boundg214 : Universal (edge g214) 17 :=
  combine_pieces g214 g215 g216 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 8 (by exact @boundg215) (by exact @boundg216) (by decide) (by decide)

def g206p1 : Rule (edge g206) :=
  labelled_rule g206 g214 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @boundg214) (by exact @boundg3) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 25 :=
  ScoreSeed.by_scores ([g206p2, g206p7, g206p1] : List (Rule (edge g206))).get 25 10 13 (by decide) middle6

noncomputable def site028385210v7 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,7,true,9,LeafCertificates.tail PortBatch.entry028385210.tree 7 true g206 25 9
    (by exact @PortBatch.case028385210) (by exact @boundg206) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g217 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,13), (9,8), (9,10), (9,11), (12,9), (14,0)]

noncomputable def middle8grade : Fin 15 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle8 : PortOrder.Middle (edge g217) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g217) middle8grade 24 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (14,0,false,0), (13,8,true,0), (12,9,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g217) (edge g13) middle8grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g218 : Edges 14 := [(0,1), (0,7), (1,6), (7,12), (8,7), (8,9), (8,10), (11,8), (13,0)]

def g219 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

theorem boundg219 : Universal (edge g219) 14 :=
  LeafCertificates.relabel g219 PortPilot.g60 ([0, 7, 8, 1, 2, 3, 4, 5, 6, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg60) (by decide)

theorem boundg218 : Universal (edge g218) 14 :=
  combine_pieces g218 g219 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg219) (by exact @boundg6) (by decide) (by decide)

def g217p2 : Rule (edge g217) :=
  labelled_rule g217 g3 g218 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg218) (by decide) (by decide)

def g220 : Edges 13 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (11,8), (12,0)]

def g221 : Edges 9 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,0)]

def g222 : Edges 4 := [(0,1), (0,2), (3,0)]

theorem boundg221 : Universal (edge g221) 14 :=
  LeafCertificates.relabel g221 PortBatch.g128 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg128) (by decide)

theorem boundg222 : Universal (edge g222) 5 :=
  LeafCertificates.relabel g222 PortPilot.g16 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg16) (by decide)

theorem boundg220 : Universal (edge g220) 14 :=
  combine_pieces g220 g221 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 5 (by exact @boundg221) (by exact @boundg222) (by decide) (by decide)

def g217p8 : Rule (edge g217) :=
  labelled_rule g217 g220 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    14 1 (by exact @boundg220) (by exact @boundg13) (by decide) (by decide)

def g223 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (8,7), (8,9), (8,10), (11,8), (13,0)]

noncomputable def middle9grade : Fin 14 → ℕ := ([0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle9 : PortOrder.Middle (edge g223) 23 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g223) middle9grade 23 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (13,0,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (12,7,true,0), (11,8,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g223) (edge g13) middle9grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g224 : Edges 13 := [(0,1), (0,6), (1,5), (6,11), (7,6), (7,8), (7,9), (10,7), (12,0)]

theorem boundg224 : Universal (edge g224) 14 :=
  LeafCertificates.relabel g224 PortPilot.g59 ([0, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5, 6, 12]).get false (by decide) (by decide) (by exact @PortPilot.boundg59) (by decide)

def g223p2 : Rule (edge g223) :=
  labelled_rule g223 g3 g224 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg224) (by decide) (by decide)

def g225 : Edges 12 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,9), (10,7), (11,0)]

def g226 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5), (7,0)]

theorem boundg226 : Universal (edge g226) 11 :=
  LeafCertificates.relabel g226 PortPilot.g37 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg37) (by decide)

theorem boundg225 : Universal (edge g225) 13 :=
  combine_pieces g225 g226 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    11 5 (by exact @boundg226) (by exact @boundg222) (by decide) (by decide)

def g223p7 : Rule (edge g223) :=
  labelled_rule g223 g225 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    13 1 (by exact @boundg225) (by exact @boundg13) (by decide) (by decide)

def g227 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (7,6), (7,8), (7,9), (10,7), (12,0)]

noncomputable def middle10grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle10 : PortOrder.Middle (edge g227) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g227) middle10grade 20 8 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (12,0,false,0), (11,6,true,0), (10,7,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g227) (edge g13) middle10grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g228 : Edges 11 := [(0,4), (1,2), (1,3), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

def g229 : Edges 8 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2), (7,0)]

theorem boundg229 : Universal (edge g229) 10 :=
  LeafCertificates.relabel g229 PortPilot.g13 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg13) (by decide)

theorem boundg228 : Universal (edge g228) 12 :=
  combine_pieces g228 g229 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg229) (by exact @boundg52) (by decide) (by decide)

def g227p1 : Rule (edge g227) :=
  labelled_rule g227 g228 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg228) (by exact @boundg13) (by decide) (by decide)

def g230 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,9), (10,0)]

theorem boundg230 : Universal (edge g230) 12 :=
  LeafCertificates.relabel g230 PortBatch.g210 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg210) (by decide)

def g227p7 : Rule (edge g227) :=
  labelled_rule g227 g13 g230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10)]).get
    1 12 (by exact @boundg13) (by exact @boundg230) (by decide) (by decide)

def g231 : Edges 12 := [(0,1), (0,5), (1,4), (5,10), (6,5), (6,7), (6,8), (9,6), (11,0)]

theorem boundg231 : Universal (edge g231) 14 :=
  combine_pieces g231 g219 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @boundg219) (by exact @boundg24) (by decide) (by decide)

def g227p2 : Rule (edge g227) :=
  labelled_rule g227 g3 g231 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg231) (by decide) (by decide)

def g232 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (6,5), (6,7), (6,8), (9,6), (11,0)]

noncomputable def middle11grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle11 : PortOrder.Middle (edge g232) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g232) middle11grade 18 8 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (10,5,true,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,0,false,0), (4,1,true,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g232) (edge g13) middle11grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g233 : Edges 10 := [(0,3), (1,0), (1,2), (4,9), (5,4), (5,6), (5,7), (8,5)]

def g234 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (4,1)]

def g235 : Edges 4 := [(0,3), (1,0), (1,2)]

theorem boundg234 : Universal (edge g234) 8 :=
  LeafCertificates.relabel g234 PortPilot.g62 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg62) (by decide)

theorem boundg235 : Universal (edge g235) 4 :=
  LeafCertificates.relabel g235 PortPilot.g29 ([0, 1, 2, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg29) (by decide)

theorem boundg233 : Universal (edge g233) 10 :=
  combine_pieces g233 g234 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @boundg234) (by exact @boundg235) (by decide) (by decide)

def g232p0 : Rule (edge g232) :=
  labelled_rule g232 g13 g233 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg233) (by decide) (by decide)

def g236 : Edges 10 := [(0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

theorem boundg236 : Universal (edge g236) 10 :=
  combine_pieces g236 g229 g38 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 2 (by exact @boundg229) (by exact @boundg38) (by decide) (by decide)

def g232p1 : Rule (edge g232) :=
  labelled_rule g232 g236 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 1 (by exact @boundg236) (by exact @boundg13) (by decide) (by decide)

def g237 : Edges 11 := [(0,1), (0,4), (1,3), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

theorem boundg237 : Universal (edge g237) 14 :=
  combine_pieces g237 g219 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg219) (by exact @boundg13) (by decide) (by decide)

def g232p2 : Rule (edge g232) :=
  labelled_rule g232 g3 g237 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg237) (by decide) (by decide)

def g238 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,9), (5,4), (5,6), (5,7), (8,5), (10,0)]

noncomputable def middle12grade : Fin 11 → ℕ := ([0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]).get

theorem middle12 : PortOrder.Middle (edge g238) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g238) middle12grade 16 7 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (0,4,false,0), (9,4,true,0), (1,0,true,0), (3,1,true,0), (2,1,false,0), (10,0,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g238) (edge g13) middle12grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g239 : Edges 9 := [(0,2), (1,0), (3,8), (4,3), (4,5), (4,6), (7,4)]

def g240 : Edges 3 := [(0,2), (1,0)]

theorem boundg240 : Universal (edge g240) 3 :=
  LeafCertificates.relabel g240 PortPilot.g22 ([0, 2, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg22) (by decide)

theorem boundg239 : Universal (edge g239) 9 :=
  combine_pieces g239 g234 g240 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 3 (by exact @boundg234) (by exact @boundg240) (by decide) (by decide)

def g238p0 : Rule (edge g238) :=
  labelled_rule g238 g13 g239 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg239) (by decide) (by decide)

def g241 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (4,6), (7,4), (8,0)]

def g242 : Edges 5 := [(0,1), (1,3), (2,1), (4,0)]

theorem boundg242 : Universal (edge g242) 5 :=
  LeafCertificates.relabel g242 PortPilot.g20 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortPilot.boundg20) (by decide)

theorem boundg241 : Universal (edge g241) 9 :=
  combine_pieces g241 g222 g242 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    5 5 (by exact @boundg222) (by exact @boundg242) (by decide) (by decide)

def g238p4 : Rule (edge g238) :=
  labelled_rule g238 g241 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg241) (by exact @boundg13) (by decide) (by decide)

def g238p2 : Rule (edge g238) :=
  labelled_rule g238 g3 g219 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg3) (by exact @boundg219) (by decide) (by decide)

def g243 : Edges 10 := [(0,1), (0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (7,4), (9,0)]

noncomputable def middle13grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle13 : PortOrder.Middle (edge g243) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g243) middle13grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (8,3,true,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g243) (edge g13) middle13grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g244 : Edges 8 := [(1,0), (2,7), (3,2), (3,4), (3,5), (6,3)]

theorem boundg244 : Universal (edge g244) 8 :=
  LeafCertificates.relabel g244 PortPilot.g61 ([7, 6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg61) (by decide)

def g243p0 : Rule (edge g243) :=
  labelled_rule g243 g13 g244 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg13) (by exact @boundg244) (by decide) (by decide)

def g245 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (6,3), (7,0)]

def g246 : Edges 4 := [(0,1), (2,1), (3,0)]

theorem boundg246 : Universal (edge g246) 4 :=
  LeafCertificates.relabel g246 g235 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg235) (by decide)

theorem boundg245 : Universal (edge g245) 8 :=
  combine_pieces g245 g222 g246 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    5 4 (by exact @boundg222) (by exact @boundg246) (by decide) (by decide)

def g243p3 : Rule (edge g243) :=
  labelled_rule g243 g245 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg245) (by exact @boundg13) (by decide) (by decide)

def g247 : Edges 9 := [(0,2), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

theorem boundg247 : Universal (edge g247) 10 :=
  combine_pieces g247 g229 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 1 (by exact @boundg229) (by exact @boundg13) (by decide) (by decide)

def g243p1 : Rule (edge g243) :=
  labelled_rule g243 g247 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg247) (by exact @boundg3) (by decide) (by decide)

def g248 : Edges 9 := [(0,1), (0,2), (2,7), (3,2), (3,4), (3,5), (6,3), (8,0)]

theorem boundg248 : Universal (edge g248) 12 :=
  LeafCertificates.relabel g248 PortBatch.g102 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg102) (by decide)

def g243p2 : Rule (edge g243) :=
  labelled_rule g243 g3 g248 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg248) (by decide) (by decide)

theorem boundg243 : Universal (edge g243) 14 :=
  ScoreSeed.by_scores ([g243p0, g243p3, g243p1, g243p2] : List (Rule (edge g243))).get 14 6 7 (by decide) middle13

def g238p3 : Rule (edge g238) :=
  labelled_rule g238 g243 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg243) (by exact @boundg3) (by decide) (by decide)

theorem boundg238 : Universal (edge g238) 16 :=
  ScoreSeed.by_scores ([g238p0, g238p4, g238p2, g238p3] : List (Rule (edge g238))).get 16 7 8 (by decide) middle12

def g232p3 : Rule (edge g232) :=
  labelled_rule g232 g238 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg238) (by exact @boundg3) (by decide) (by decide)

theorem boundg232 : Universal (edge g232) 18 :=
  ScoreSeed.by_scores ([g232p0, g232p1, g232p2, g232p3] : List (Rule (edge g232))).get 18 8 9 (by decide) middle11

def g227p3 : Rule (edge g227) :=
  labelled_rule g227 g232 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg232) (by exact @boundg3) (by decide) (by decide)

theorem boundg227 : Universal (edge g227) 20 :=
  ScoreSeed.by_scores ([g227p1, g227p7, g227p2, g227p3] : List (Rule (edge g227))).get 20 8 11 (by decide) middle10

def g223p3 : Rule (edge g223) :=
  labelled_rule g223 g227 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg227) (by exact @boundg3) (by decide) (by decide)

theorem boundg223 : Universal (edge g223) 23 :=
  ScoreSeed.by_scores ([g223p2, g223p7, g223p3] : List (Rule (edge g223))).get 23 10 13 (by decide) middle9

def g217p3 : Rule (edge g217) :=
  labelled_rule g217 g223 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 0 (by exact @boundg223) (by exact @boundg3) (by decide) (by decide)

theorem boundg217 : Universal (edge g217) 24 :=
  ScoreSeed.by_scores ([g217p2, g217p8, g217p3] : List (Rule (edge g217))).get 24 10 13 (by decide) middle8

noncomputable def site028385210v10 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,10,true,8,LeafCertificates.tail PortBatch.entry028385210.tree 10 true g217 24 8
    (by exact @PortBatch.case028385210) (by exact @boundg217) (by decide) {10,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385210v11 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,11,true,8,LeafCertificates.tail PortBatch.entry028385210.tree 11 true g217 24 8
    (by exact @PortBatch.case028385210) (by exact @boundg217) (by decide) {11,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385210v12 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,12,true,8,LeafCertificates.tail PortBatch.entry028385210.tree 12 true g217 24 8
    (by exact @PortBatch.case028385210) (by exact @boundg217) (by decide) {12,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g249 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,13), (9,8), (9,10), (9,11), (9,12), (14,0)]

noncomputable def middle14grade : Fin 15 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle14 : PortOrder.Middle (edge g249) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g249) middle14grade 26 11 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (7,1,true,0), (13,8,true,0), (14,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g249) (edge g13) middle14grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g250 : Edges 14 := [(0,1), (0,7), (1,6), (7,12), (8,7), (8,9), (8,10), (8,11), (13,0)]

def g251 : Edges 10 := [(0,1), (0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

theorem boundg251 : Universal (edge g251) 14 :=
  LeafCertificates.relabel g251 PortPilot.g54 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg54) (by decide)

theorem boundg250 : Universal (edge g250) 14 :=
  combine_pieces g250 g251 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg251) (by exact @boundg6) (by decide) (by decide)

def g249p2 : Rule (edge g249) :=
  labelled_rule g249 g3 g250 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg250) (by decide) (by decide)

def g252 : Edges 13 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (8,11), (12,0)]

def g253 : Edges 4 := [(0,1), (0,2), (0,3)]

theorem boundg253 : Universal (edge g253) 6 :=
  LeafCertificates.relabel g253 g101 ([1, 0, 2, 3]).get true (by decide) (by decide) (by exact @boundg101) (by decide)

theorem boundg252 : Universal (edge g252) 15 :=
  combine_pieces g252 g221 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg221) (by exact @boundg253) (by decide) (by decide)

def g249p8 : Rule (edge g249) :=
  labelled_rule g249 g252 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 0), .inl 12]).get
    15 1 (by exact @boundg252) (by exact @boundg13) (by decide) (by decide)

def g254 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,12), (8,7), (8,9), (8,10), (8,11), (13,0)]

noncomputable def middle15grade : Fin 14 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle15 : PortOrder.Middle (edge g254) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g254) middle15grade 24 10 13 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (13,0,false,0), (12,7,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g254) (edge g13) middle15grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g255 : Edges 13 := [(0,1), (0,6), (1,5), (6,11), (7,6), (7,8), (7,9), (7,10), (12,0)]

theorem boundg255 : Universal (edge g255) 14 :=
  LeafCertificates.relabel g255 PortPilot.g115 ([0, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5, 6, 12]).get false (by decide) (by decide) (by exact @PortPilot.boundg115) (by decide)

def g254p2 : Rule (edge g254) :=
  labelled_rule g254 g3 g255 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg255) (by decide) (by decide)

def g256 : Edges 12 := [(0,5), (1,2), (1,3), (1,4), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0)]

theorem boundg256 : Universal (edge g256) 14 :=
  combine_pieces g256 g226 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg226) (by exact @boundg253) (by decide) (by decide)

def g254p1 : Rule (edge g254) :=
  labelled_rule g254 g256 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg256) (by exact @boundg13) (by decide) (by decide)

def g257 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,11), (7,6), (7,8), (7,9), (7,10), (12,0)]

noncomputable def middle16grade : Fin 13 → ℕ := ([0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle16 : PortOrder.Middle (edge g257) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g257) middle16grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,0,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g257) (edge g13) middle16grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g258 : Edges 12 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10), (11,0)]

theorem boundg258 : Universal (edge g258) 12 :=
  LeafCertificates.relabel g258 PortPilot.g110 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortPilot.boundg110) (by decide)

def g257p7 : Rule (edge g257) :=
  labelled_rule g257 g3 g258 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg3) (by exact @boundg258) (by decide) (by decide)

def g259 : Edges 11 := [(0,4), (1,2), (1,3), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0)]

theorem boundg259 : Universal (edge g259) 12 :=
  combine_pieces g259 g226 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg226) (by exact @boundg52) (by decide) (by decide)

def g257p1 : Rule (edge g257) :=
  labelled_rule g257 g259 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg259) (by exact @boundg13) (by decide) (by decide)

def g260 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,10), (6,5), (6,7), (6,8), (6,9), (11,0)]

noncomputable def middle17grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle17 : PortOrder.Middle (edge g260) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g260) middle17grade 19 8 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (10,5,true,0), (4,1,true,0), (11,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g260) (edge g13) middle17grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g261 : Edges 10 := [(0,3), (1,0), (1,2), (4,9), (5,4), (5,6), (5,7), (5,8)]

def g262 : Edges 6 := [(0,5), (1,0), (1,2), (1,3), (1,4)]

def g263 : Edges 5 := [(0,4)]

theorem boundg263 : Universal (edge g263) 5 :=
  LeafCertificates.relabel g263 PortPilot.g4 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg4) (by decide)

def g262p1 : Rule (edge g262) :=
  labelled_rule g262 g3 g263 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg263) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 10 :=
  by_window ([g262p1] : List (Rule (edge g262))).get 10 0 5 (by decide) (by decide)

theorem boundg261 : Universal (edge g261) 10 :=
  combine_pieces g261 g262 g235 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg262) (by exact @boundg235) (by decide) (by decide)

def g260p0 : Rule (edge g260) :=
  labelled_rule g260 g13 g261 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg261) (by decide) (by decide)

def g264 : Edges 10 := [(0,3), (1,2), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

theorem boundg264 : Universal (edge g264) 11 :=
  combine_pieces g264 g226 g38 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg226) (by exact @boundg38) (by decide) (by decide)

def g260p1 : Rule (edge g260) :=
  labelled_rule g260 g264 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @boundg264) (by exact @boundg13) (by decide) (by decide)

def g265 : Edges 11 := [(0,1), (0,4), (1,3), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0)]

theorem boundg265 : Universal (edge g265) 14 :=
  combine_pieces g265 g251 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg251) (by exact @boundg13) (by decide) (by decide)

def g260p2 : Rule (edge g260) :=
  labelled_rule g260 g3 g265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg3) (by exact @boundg265) (by decide) (by decide)

def g266 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,9), (5,4), (5,6), (5,7), (5,8), (10,0)]

noncomputable def middle18grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle18 : PortOrder.Middle (edge g266) 16 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g266) middle18grade 16 7 9 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,0,false,0), (9,4,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g266) (edge g13) middle18grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g267 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,0)]

theorem boundg267 : Universal (edge g267) 9 :=
  combine_pieces g267 g253 g242 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inr 4]).get
    6 5 (by exact @boundg253) (by exact @boundg242) (by decide) (by decide)

def g266p4 : Rule (edge g266) :=
  labelled_rule g266 g267 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inl 8]).get
    9 1 (by exact @boundg267) (by exact @boundg13) (by decide) (by decide)

def g268 : Edges 10 := [(0,1), (0,4), (1,3), (2,1), (4,8), (9,0)]

theorem boundg268 : Universal (edge g268) 10 :=
  LeafCertificates.relabel g268 PortPilot.g97 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg97) (by decide)

def g266p5 : Rule (edge g266) :=
  labelled_rule g266 g3 g268 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg3) (by exact @boundg268) (by decide) (by decide)

def g269 : Edges 10 := [(0,1), (0,3), (2,1), (3,8), (4,3), (4,5), (4,6), (4,7), (9,0)]

noncomputable def middle19grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle19 : PortOrder.Middle (edge g269) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g269) middle19grade 15 7 8 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (7,4,true,0), (9,0,false,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g269) (edge g13) middle19grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g270 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,0)]

theorem boundg270 : Universal (edge g270) 8 :=
  LeafCertificates.relabel g270 PortBatch.g619 ([5, 6, 7, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg619) (by decide)

def g269p3 : Rule (edge g269) :=
  labelled_rule g269 g270 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7]).get
    8 1 (by exact @boundg270) (by exact @boundg13) (by decide) (by decide)

def g271 : Edges 9 := [(0,1), (0,3), (2,1), (3,7), (8,0)]

theorem boundg271 : Universal (edge g271) 9 :=
  LeafCertificates.relabel g271 PortPilot.g100 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg100) (by decide)

def g269p4 : Rule (edge g269) :=
  labelled_rule g269 g3 g271 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg271) (by decide) (by decide)

def g272 : Edges 9 := [(0,2), (2,7), (3,2), (3,4), (3,5), (3,6), (8,0)]

theorem boundg272 : Universal (edge g272) 11 :=
  combine_pieces g272 g226 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg226) (by exact @boundg13) (by decide) (by decide)

def g269p1 : Rule (edge g269) :=
  labelled_rule g269 g272 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg272) (by exact @boundg3) (by decide) (by decide)

theorem boundg269 : Universal (edge g269) 15 :=
  ScoreSeed.by_scores ([g269p3, g269p4, g269p1] : List (Rule (edge g269))).get 15 7 8 (by decide) middle19

def g266p3 : Rule (edge g266) :=
  labelled_rule g266 g269 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg269) (by exact @boundg3) (by decide) (by decide)

theorem boundg266 : Universal (edge g266) 16 :=
  ScoreSeed.by_scores ([g266p4, g266p5, g266p3] : List (Rule (edge g266))).get 16 7 9 (by decide) middle18

def g260p3 : Rule (edge g260) :=
  labelled_rule g260 g266 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg266) (by exact @boundg3) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 19 :=
  ScoreSeed.by_scores ([g260p0, g260p1, g260p2, g260p3] : List (Rule (edge g260))).get 19 8 9 (by decide) middle17

def g257p3 : Rule (edge g257) :=
  labelled_rule g257 g260 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 0 (by exact @boundg260) (by exact @boundg3) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 21 :=
  ScoreSeed.by_scores ([g257p7, g257p1, g257p3] : List (Rule (edge g257))).get 21 9 11 (by decide) middle16

def g254p3 : Rule (edge g254) :=
  labelled_rule g254 g257 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg257) (by exact @boundg3) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 24 :=
  ScoreSeed.by_scores ([g254p2, g254p1, g254p3] : List (Rule (edge g254))).get 24 10 13 (by decide) middle15

def g249p3 : Rule (edge g249) :=
  labelled_rule g249 g254 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg254) (by exact @boundg3) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 26 :=
  ScoreSeed.by_scores ([g249p2, g249p8, g249p3] : List (Rule (edge g249))).get 26 11 13 (by decide) middle14

noncomputable def site028385210v13 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,13,false,10,LeafCertificates.tail PortBatch.entry028385210.tree 13 false g249 26 10
    (by exact @PortBatch.case028385210) (by exact @boundg249) (by decide) {13,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g273 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (9,8), (9,10), (9,11), (9,12), (13,9), (14,0)]

noncomputable def middle20grade : Fin 15 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle20 : PortOrder.Middle (edge g273) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g273) middle20grade 26 10 14 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (6,2,true,0), (7,1,true,0), (14,0,false,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g273) (edge g13) middle20grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g274 : Edges 14 := [(0,1), (0,7), (1,6), (8,7), (8,9), (8,10), (8,11), (12,8), (13,0)]

def g275 : Edges 10 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (4,7), (8,4), (9,0)]

noncomputable def middle21grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle21 : PortOrder.Middle (edge g275) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g275) middle21grade 15 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (8,4,false,0), (9,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g275) (edge g13) middle21grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g276 : Edges 9 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3), (8,0)]

theorem boundg276 : Universal (edge g276) 9 :=
  LeafCertificates.relabel g276 PortPilot.g43 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg43) (by decide)

def g275p3 : Rule (edge g275) :=
  labelled_rule g275 g276 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg276) (by exact @boundg3) (by decide) (by decide)

def g277 : Edges 8 := [(0,1), (0,3), (1,2), (7,0)]

theorem boundg277 : Universal (edge g277) 8 :=
  LeafCertificates.relabel g277 PortPilot.g51 ([0, 2, 6, 1, 3, 4, 5, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg51) (by decide)

def g275p4 : Rule (edge g275) :=
  labelled_rule g275 g13 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg13) (by exact @boundg277) (by decide) (by decide)

def g278 : Edges 9 := [(0,1), (0,3), (1,2), (4,3), (4,5), (4,6), (4,7), (8,0)]

noncomputable def middle22grade : Fin 9 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0]).get

theorem middle22 : PortOrder.Middle (edge g278) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g278) middle22grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g278) (edge g13) middle22grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g279 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,0)]

theorem boundg279 : Universal (edge g279) 8 :=
  LeafCertificates.relabel g279 PortPilot.g56 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortPilot.boundg56) (by decide)

def g278p3 : Rule (edge g278) :=
  labelled_rule g278 g279 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg279) (by exact @boundg3) (by decide) (by decide)

def g278p4 : Rule (edge g278) :=
  labelled_rule g278 g3 g277 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg277) (by decide) (by decide)

theorem boundg278 : Universal (edge g278) 14 :=
  ScoreSeed.by_scores ([g278p3, g278p4] : List (Rule (edge g278))).get 14 6 7 (by decide) middle22

def g275p8 : Rule (edge g275) :=
  labelled_rule g275 g3 g278 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8)]).get
    0 14 (by exact @boundg3) (by exact @boundg278) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 15 :=
  ScoreSeed.by_scores ([g275p3, g275p4, g275p8] : List (Rule (edge g275))).get 15 6 7 (by decide) middle21

theorem boundg274 : Universal (edge g274) 15 :=
  combine_pieces g274 g275 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg275) (by exact @boundg6) (by decide) (by decide)

def g273p2 : Rule (edge g273) :=
  labelled_rule g273 g3 g274 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg274) (by decide) (by decide)

def g280 : Edges 14 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (8,11), (12,8), (13,0)]

theorem boundg280 : Universal (edge g280) 16 :=
  combine_pieces g280 g221 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8]).get
    14 7 (by exact @boundg221) (by exact @boundg211) (by decide) (by decide)

def g273p8 : Rule (edge g273) :=
  labelled_rule g273 g280 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg280) (by exact @boundg3) (by decide) (by decide)

theorem boundg273 : Universal (edge g273) 26 :=
  ScoreSeed.by_scores ([g273p2, g273p8] : List (Rule (edge g273))).get 26 10 14 (by decide) middle20

noncomputable def site028385210v14 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,14,true,10,LeafCertificates.tail PortBatch.entry028385210.tree 14 true g273 26 10
    (by exact @PortBatch.case028385210) (by exact @boundg273) (by decide) {14,8}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g281 : Edges 15 := [(0,1), (0,8), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,14), (9,8), (9,10), (9,11), (9,12), (13,9)]

noncomputable def middle23grade : Fin 15 → ℕ := ([0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle23 : PortOrder.Middle (edge g281) 26 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g281) middle23grade 26 11 13 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (7,1,true,0), (14,8,true,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g281) (edge g13) middle23grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g282 : Edges 14 := [(0,1), (0,7), (1,6), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

def g283 : Edges 10 := [(0,1), (0,3), (1,2), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

noncomputable def middle24grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle24 : PortOrder.Middle (edge g283) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g283) middle24grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g283) (edge g13) middle24grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g284 : Edges 8 := [(0,1), (1,2), (3,4), (3,5), (3,6), (7,3)]

theorem boundg284 : Universal (edge g284) 8 :=
  LeafCertificates.relabel g284 PortPilot.g50 ([7, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg50) (by decide)

def g283p3 : Rule (edge g283) :=
  labelled_rule g283 g284 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    8 1 (by exact @boundg284) (by exact @boundg13) (by decide) (by decide)

def g285 : Edges 8 := [(0,1), (0,3), (1,2), (3,7)]

def g286 : Edges 5 := [(0,1), (0,3), (1,2), (3,4)]

theorem boundg286 : Universal (edge g286) 5 :=
  LeafCertificates.relabel g286 PortPilot.g27 ([1, 0, 4, 2, 3]).get true (by decide) (by decide) (by exact @PortPilot.boundg27) (by decide)

theorem boundg285 : Universal (edge g285) 8 :=
  combine_pieces g285 g286 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg286) (by exact @boundg26) (by decide) (by decide)

def g283p4 : Rule (edge g283) :=
  labelled_rule g283 g13 g285 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg13) (by exact @boundg285) (by decide) (by decide)

def g287 : Edges 9 := [(0,1), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

def g288 : Edges 7 := [(0,6), (1,0), (1,2), (1,3), (1,4), (5,1)]

theorem boundg288 : Universal (edge g288) 11 :=
  LeafCertificates.relabel g288 PortPilot.g2 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg2) (by decide)

theorem boundg287 : Universal (edge g287) 11 :=
  combine_pieces g287 g288 g38 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 2 (by exact @boundg288) (by exact @boundg38) (by decide) (by decide)

def g283p0 : Rule (edge g283) :=
  labelled_rule g283 g3 g287 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg3) (by exact @boundg287) (by decide) (by decide)

def g289 : Edges 9 := [(0,1), (0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

noncomputable def middle25grade : Fin 9 → ℕ := ([0, 0, 0, 6, 0, 0, 0, 0, 0]).get

theorem middle25 : PortOrder.Middle (edge g289) 12 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g289) middle25grade 12 5 6 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,0,true,0), (6,3,true,0), (8,2,true,0), (7,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g289) (edge g13) middle25grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g290 : Edges 7 := [(0,1), (2,3), (2,4), (2,5), (6,2)]

theorem boundg290 : Universal (edge g290) 7 :=
  LeafCertificates.relabel g290 PortPilot.g9 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg9) (by decide)

def g289p2 : Rule (edge g289) :=
  labelled_rule g289 g290 g13 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0)]).get
    7 1 (by exact @boundg290) (by exact @boundg13) (by decide) (by decide)

def g291 : Edges 7 := [(0,1), (0,2), (2,6)]

theorem boundg291 : Universal (edge g291) 7 :=
  LeafCertificates.relabel g291 PortBatch.g675 ([2, 3, 1, 4, 5, 6, 0]).get false (by decide) (by decide) (by exact @PortBatch.boundg675) (by decide)

def g289p3 : Rule (edge g289) :=
  labelled_rule g289 g13 g291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @boundg13) (by exact @boundg291) (by decide) (by decide)

def g292 : Edges 8 := [(1,7), (2,1), (2,3), (2,4), (2,5), (6,2)]

theorem boundg292 : Universal (edge g292) 11 :=
  combine_pieces g292 g288 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 1 (by exact @boundg288) (by exact @boundg13) (by decide) (by decide)

def g289p0 : Rule (edge g289) :=
  labelled_rule g289 g3 g292 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @boundg3) (by exact @boundg292) (by decide) (by decide)

def g293 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (6,2)]

noncomputable def middle26grade : Fin 8 → ℕ := ([0, 0, 5, 0, 0, 0, 0, 0]).get

theorem middle26 : PortOrder.Middle (edge g293) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g293) middle26grade 11 4 5 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,1,true,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g293) (edge g13) middle26grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g294 : Edges 6 := [(0,1), (1,5)]

theorem boundg294 : Universal (edge g294) 6 :=
  LeafCertificates.relabel g294 PortBatch.g322 ([5, 0, 2, 3, 4, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg322) (by decide)

def g293p2 : Rule (edge g293) :=
  labelled_rule g293 g13 g294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5)]).get
    1 6 (by exact @boundg13) (by exact @boundg294) (by decide) (by decide)

def g295 : Edges 6 := [(1,2), (1,3), (1,4), (5,1)]

theorem boundg295 : Universal (edge g295) 7 :=
  LeafCertificates.relabel g295 PortBatch.g373 ([5, 1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg373) (by decide)

def g293p1 : Rule (edge g293) :=
  labelled_rule g293 g295 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    7 1 (by exact @boundg295) (by exact @boundg13) (by decide) (by decide)

def g296 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (5,2)]

theorem boundg296 : Universal (edge g296) 9 :=
  LeafCertificates.relabel g296 PortBatch.g942 ([6, 0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg942) (by decide)

def g293p3 : Rule (edge g293) :=
  labelled_rule g293 g296 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg296) (by exact @boundg3) (by decide) (by decide)

def g297 : Edges 7 := [(0,1), (1,6), (2,1), (2,3), (2,4), (2,5)]

theorem boundg297 : Universal (edge g297) 10 :=
  LeafCertificates.relabel g297 PortBatch.g898 ([5, 0, 1, 2, 3, 4, 6]).get true (by decide) (by decide) (by exact @PortBatch.boundg898) (by decide)

def g293p6 : Rule (edge g293) :=
  labelled_rule g293 g3 g297 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg3) (by exact @boundg297) (by decide) (by decide)

theorem boundg293 : Universal (edge g293) 11 :=
  ScoreSeed.by_scores ([g293p2, g293p1, g293p3, g293p6] : List (Rule (edge g293))).get 11 4 5 (by decide) middle26

def g289p1 : Rule (edge g289) :=
  labelled_rule g289 g293 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg293) (by exact @boundg3) (by decide) (by decide)

theorem boundg289 : Universal (edge g289) 12 :=
  ScoreSeed.by_scores ([g289p2, g289p3, g289p0, g289p1] : List (Rule (edge g289))).get 12 5 6 (by decide) middle25

def g283p2 : Rule (edge g283) :=
  labelled_rule g283 g289 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 0 (by exact @boundg289) (by exact @boundg3) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 14 :=
  ScoreSeed.by_scores ([g283p3, g283p4, g283p0, g283p2] : List (Rule (edge g283))).get 14 6 7 (by decide) middle24

theorem boundg282 : Universal (edge g282) 14 :=
  combine_pieces g282 g283 g6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 4 (by exact @boundg283) (by exact @boundg6) (by decide) (by decide)

def g281p2 : Rule (edge g281) :=
  labelled_rule g281 g3 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @boundg3) (by exact @boundg282) (by decide) (by decide)

def g298 : Edges 13 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6), (8,9), (8,10), (8,11), (12,8)]

def g299 : Edges 8 := [(0,1), (1,7), (2,1), (2,3), (2,4), (2,5), (2,6)]

theorem boundg299 : Universal (edge g299) 13 :=
  LeafCertificates.relabel g299 PortBatch.g897 ([6, 0, 1, 2, 3, 4, 5, 7]).get true (by decide) (by decide) (by exact @PortBatch.boundg897) (by decide)

theorem boundg298 : Universal (edge g298) 15 :=
  combine_pieces g298 g299 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    13 7 (by exact @boundg299) (by exact @boundg211) (by decide) (by decide)

def g281p8 : Rule (edge g281) :=
  labelled_rule g281 g298 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 0)]).get
    15 1 (by exact @boundg298) (by exact @boundg13) (by decide) (by decide)

def g300 : Edges 14 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,13), (8,7), (8,9), (8,10), (8,11), (12,8)]

noncomputable def middle27grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]).get

theorem middle27 : PortOrder.Middle (edge g300) 24 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g300) middle27grade 24 10 12 {8}
    [(7,8,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,7,true,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g300) (edge g13) middle27grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g301 : Edges 13 := [(0,1), (0,6), (1,5), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

theorem boundg301 : Universal (edge g301) 14 :=
  combine_pieces g301 g283 g26 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @boundg283) (by exact @boundg26) (by decide) (by decide)

def g300p2 : Rule (edge g300) :=
  labelled_rule g300 g3 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg301) (by decide) (by decide)

def g302 : Edges 12 := [(0,5), (1,2), (1,3), (1,4), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

theorem boundg302 : Universal (edge g302) 14 :=
  combine_pieces g302 g293 g253 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg293) (by exact @boundg253) (by decide) (by decide)

def g300p1 : Rule (edge g300) :=
  labelled_rule g300 g302 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 1 (by exact @boundg302) (by exact @boundg13) (by decide) (by decide)

def g303 : Edges 13 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,12), (7,6), (7,8), (7,9), (7,10), (11,7)]

noncomputable def middle28grade : Fin 13 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0]).get

theorem middle28 : PortOrder.Middle (edge g303) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g303) middle28grade 21 9 10 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,6,true,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g303) (edge g13) middle28grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g304 : Edges 11 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,10)]

def g305 : Edges 8 := [(0,1), (0,6), (1,5), (2,1), (2,3), (2,4), (6,7)]

noncomputable def middle29grade : Fin 8 → ℕ := ([0, 5, 0, 0, 0, 0, 0, 0]).get

theorem middle29 : PortOrder.Middle (edge g305) 11 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g305) middle29grade 11 5 6 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g305) (edge g13) middle29grade {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g306 : Edges 7 := [(0,4), (1,0), (1,2), (1,3), (5,6)]

theorem boundg306 : Universal (edge g306) 7 :=
  LeafCertificates.relabel g306 PortPilot.g86 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg86) (by decide)

def g305p0 : Rule (edge g305) :=
  labelled_rule g305 g3 g306 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg3) (by exact @boundg306) (by decide) (by decide)

def g307 : Edges 6 := [(0,4), (1,2), (1,3), (4,5)]

theorem boundg307 : Universal (edge g307) 6 :=
  LeafCertificates.relabel g307 PortBatch.g105 ([5, 2, 3, 4, 0, 1]).get false (by decide) (by decide) (by exact @PortBatch.boundg105) (by decide)

def g305p1 : Rule (edge g305) :=
  labelled_rule g305 g307 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5]).get
    6 1 (by exact @boundg307) (by exact @boundg13) (by decide) (by decide)

def g308 : Edges 7 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,6)]

noncomputable def middle30grade : Fin 7 → ℕ := ([0, 4, 0, 0, 0, 0, 0]).get

theorem middle30 : PortOrder.Middle (edge g308) 9 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g308) middle30grade 9 4 5 {1}
    [(0,1,false,0), (2,1,false,0), (5,0,true,0), (3,2,true,0), (6,5,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g308) (edge g13) middle30grade {1} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g309 : Edges 6 := [(0,3), (1,0), (1,2), (4,5)]

theorem boundg309 : Universal (edge g309) 6 :=
  LeafCertificates.relabel g309 PortPilot.g82 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortPilot.boundg82) (by decide)

def g308p0 : Rule (edge g308) :=
  labelled_rule g308 g3 g309 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg309) (by decide) (by decide)

def g310 : Edges 5 := [(0,3), (1,2), (3,4)]

theorem boundg310 : Universal (edge g310) 5 :=
  LeafCertificates.relabel g310 PortPilot.g21 ([3, 4, 0, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg21) (by decide)

def g308p1 : Rule (edge g308) :=
  labelled_rule g308 g310 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inr (.inl 0), .inl 3, .inl 4]).get
    5 1 (by exact @boundg310) (by exact @boundg13) (by decide) (by decide)

def g311 : Edges 6 := [(0,1), (0,4), (1,3), (2,1), (4,5)]

theorem boundg311 : Universal (edge g311) 7 :=
  LeafCertificates.relabel g311 PortBatch.g315 ([1, 0, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @PortBatch.boundg315) (by decide)

def g308p3 : Rule (edge g308) :=
  labelled_rule g308 g311 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    7 0 (by exact @boundg311) (by exact @boundg3) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 9 :=
  ScoreSeed.by_scores ([g308p0, g308p1, g308p3] : List (Rule (edge g308))).get 9 4 5 (by decide) middle30

def g305p3 : Rule (edge g305) :=
  labelled_rule g305 g308 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 0 (by exact @boundg308) (by exact @boundg3) (by decide) (by decide)

theorem boundg305 : Universal (edge g305) 11 :=
  ScoreSeed.by_scores ([g305p0, g305p1, g305p3] : List (Rule (edge g305))).get 11 5 6 (by decide) middle29

theorem boundg304 : Universal (edge g304) 11 :=
  combine_pieces g304 g305 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    11 3 (by exact @boundg305) (by exact @boundg26) (by decide) (by decide)

def g303p7 : Rule (edge g303) :=
  labelled_rule g303 g13 g304 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10)]).get
    1 11 (by exact @boundg13) (by exact @boundg304) (by decide) (by decide)

def g312 : Edges 11 := [(0,4), (1,2), (1,3), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg312 : Universal (edge g312) 12 :=
  combine_pieces g312 g293 g52 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg293) (by exact @boundg52) (by decide) (by decide)

def g303p1 : Rule (edge g303) :=
  labelled_rule g303 g312 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg312) (by exact @boundg13) (by decide) (by decide)

def g313 : Edges 12 := [(0,4), (1,0), (1,2), (1,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

def g314 : Edges 5 := [(0,4), (1,0), (1,2), (1,3)]

theorem boundg314 : Universal (edge g314) 7 :=
  LeafCertificates.relabel g314 PortPilot.g64 ([0, 1, 2, 3, 4]).get false (by decide) (by decide) (by exact @PortPilot.boundg64) (by decide)

theorem boundg313 : Universal (edge g313) 14 :=
  combine_pieces g313 g288 g314 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 7 (by exact @boundg288) (by exact @boundg314) (by decide) (by decide)

def g303p0 : Rule (edge g303) :=
  labelled_rule g303 g3 g313 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @boundg3) (by exact @boundg313) (by decide) (by decide)

def g315 : Edges 12 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,11), (6,5), (6,7), (6,8), (6,9), (10,6)]

noncomputable def middle31grade : Fin 12 → ℕ := ([0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0]).get

theorem middle31 : PortOrder.Middle (edge g315) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g315) middle31grade 18 8 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g315) (edge g13) middle31grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g316 : Edges 11 := [(0,3), (1,0), (1,2), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

theorem boundg316 : Universal (edge g316) 11 :=
  LeafCertificates.relabel g316 PortPilot.g106 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortPilot.boundg106) (by decide)

def g315p0 : Rule (edge g315) :=
  labelled_rule g315 g3 g316 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg3) (by exact @boundg316) (by decide) (by decide)

def g317 : Edges 10 := [(0,1), (1,4), (2,1), (2,3), (5,6), (5,7), (5,8), (9,5)]

def g318 : Edges 5 := [(0,1), (1,4), (2,1), (2,3)]

theorem boundg318 : Universal (edge g318) 5 :=
  LeafCertificates.relabel g318 PortBatch.g314 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg314) (by decide)

theorem boundg317 : Universal (edge g317) 10 :=
  combine_pieces g317 g211 g318 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg211) (by exact @boundg318) (by decide) (by decide)

def g315p5 : Rule (edge g315) :=
  labelled_rule g315 g317 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg317) (by exact @boundg13) (by decide) (by decide)

def g319 : Edges 11 := [(0,1), (0,4), (1,3), (2,1), (4,10), (5,4), (5,6), (5,7), (5,8), (9,5)]

noncomputable def middle32grade : Fin 11 → ℕ := ([0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

theorem middle32 : PortOrder.Middle (edge g319) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g319) middle32grade 16 6 8 {1}
    [(0,1,false,0), (4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (2,1,false,0), (10,4,true,0), (3,1,true,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g319) (edge g13) middle32grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g320 : Edges 9 := [(0,1), (0,4), (1,3), (2,1), (4,8)]

theorem boundg320 : Universal (edge g320) 9 :=
  combine_pieces g320 g311 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    7 3 (by exact @boundg311) (by exact @boundg26) (by decide) (by decide)

def g319p5 : Rule (edge g319) :=
  labelled_rule g319 g13 g320 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8)]).get
    1 9 (by exact @boundg13) (by exact @boundg320) (by decide) (by decide)

def g321 : Edges 9 := [(0,1), (1,3), (2,1), (4,5), (4,6), (4,7), (8,4)]

theorem boundg321 : Universal (edge g321) 10 :=
  LeafCertificates.relabel g321 PortBatch.g361 ([7, 0, 8, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg361) (by decide)

def g319p4 : Rule (edge g319) :=
  labelled_rule g319 g321 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 0)]).get
    10 1 (by exact @boundg321) (by exact @boundg13) (by decide) (by decide)

def g322 : Edges 10 := [(0,2), (1,0), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

theorem boundg322 : Universal (edge g322) 11 :=
  combine_pieces g322 g288 g240 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @boundg288) (by exact @boundg240) (by decide) (by decide)

def g319p0 : Rule (edge g319) :=
  labelled_rule g319 g3 g322 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @boundg3) (by exact @boundg322) (by decide) (by decide)

def g323 : Edges 10 := [(0,1), (0,3), (2,1), (3,9), (4,3), (4,5), (4,6), (4,7), (8,4)]

noncomputable def middle33grade : Fin 10 → ℕ := ([0, 0, 0, 0, 7, 0, 0, 0, 0, 0]).get

theorem middle33 : PortOrder.Middle (edge g323) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g323) middle33grade 15 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (9,3,true,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g323) (edge g13) middle33grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g324 : Edges 8 := [(0,1), (0,3), (2,1), (3,7)]

def g325 : Edges 5 := [(0,1), (0,3), (2,1), (3,4)]

theorem boundg325 : Universal (edge g325) 5 :=
  PortSmall.certified g325 [(0,1), (1,2), (2,3), (3,4)] [(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]
    [([0, 4, 3, 1, 2]).get, ([0, 1, 4, 2, 3]).get, ([0, 3, 2, 1, 4]).get, ([2, 0, 4, 3, 1]).get, ([1, 3, 2, 4, 0]).get, ([4, 0, 2, 1, 3]).get, ([3, 0, 4, 1, 2]).get] (by decide) (by decide) (by decide)

theorem boundg324 : Universal (edge g324) 8 :=
  combine_pieces g324 g325 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4]).get
    5 3 (by exact @boundg325) (by exact @boundg26) (by decide) (by decide)

def g323p4 : Rule (edge g323) :=
  labelled_rule g323 g13 g324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg13) (by exact @boundg324) (by decide) (by decide)

def g326 : Edges 8 := [(0,1), (2,1), (3,4), (3,5), (3,6), (7,3)]

theorem boundg326 : Universal (edge g326) 9 :=
  LeafCertificates.relabel g326 PortBatch.g320 ([6, 0, 7, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg320) (by decide)

def g323p3 : Rule (edge g323) :=
  labelled_rule g323 g326 g13 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0)]).get
    9 1 (by exact @boundg326) (by exact @boundg13) (by decide) (by decide)

def g327 : Edges 9 := [(1,0), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

theorem boundg327 : Universal (edge g327) 11 :=
  LeafCertificates.relabel g327 g287 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg287) (by decide)

def g323p0 : Rule (edge g323) :=
  labelled_rule g323 g3 g327 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @boundg3) (by exact @boundg327) (by decide) (by decide)

def g328 : Edges 9 := [(0,2), (2,8), (3,2), (3,4), (3,5), (3,6), (7,3)]

theorem boundg328 : Universal (edge g328) 11 :=
  combine_pieces g328 g293 g13 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg293) (by exact @boundg13) (by decide) (by decide)

def g323p1 : Rule (edge g323) :=
  labelled_rule g323 g328 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 0 (by exact @boundg328) (by exact @boundg3) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 15 :=
  ScoreSeed.by_scores ([g323p4, g323p3, g323p0, g323p1] : List (Rule (edge g323))).get 15 6 7 (by decide) middle33

def g319p3 : Rule (edge g319) :=
  labelled_rule g319 g323 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @boundg323) (by exact @boundg3) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 16 :=
  ScoreSeed.by_scores ([g319p5, g319p4, g319p0, g319p3] : List (Rule (edge g319))).get 16 6 8 (by decide) middle32

def g315p3 : Rule (edge g315) :=
  labelled_rule g315 g319 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg319) (by exact @boundg3) (by decide) (by decide)

def g329 : Edges 10 := [(0,1), (0,5), (1,4), (2,1), (2,3), (5,9)]

theorem boundg329 : Universal (edge g329) 10 :=
  combine_pieces g329 g308 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6]).get
    9 3 (by exact @boundg308) (by exact @boundg26) (by decide) (by decide)

def g315p6 : Rule (edge g315) :=
  labelled_rule g315 g13 g329 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg13) (by exact @boundg329) (by decide) (by decide)

theorem boundg315 : Universal (edge g315) 18 :=
  ScoreSeed.by_scores ([g315p0, g315p5, g315p3, g315p6] : List (Rule (edge g315))).get 18 8 9 (by decide) middle31

def g303p3 : Rule (edge g303) :=
  labelled_rule g303 g315 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg315) (by exact @boundg3) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 21 :=
  ScoreSeed.by_scores ([g303p7, g303p1, g303p0, g303p3] : List (Rule (edge g303))).get 21 9 10 (by decide) middle28

def g300p3 : Rule (edge g300) :=
  labelled_rule g300 g303 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg303) (by exact @boundg3) (by decide) (by decide)

def g330 : Edges 12 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,11)]

def g331 : Edges 9 := [(0,1), (0,7), (1,6), (2,1), (2,3), (2,4), (2,5), (7,8)]

noncomputable def middle34grade : Fin 9 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0, 0]).get

theorem middle34 : PortOrder.Middle (edge g331) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g331) middle34grade 13 6 7 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g331) (edge g13) middle34grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g332 : Edges 7 := [(0,5), (1,2), (1,3), (1,4), (5,6)]

theorem boundg332 : Universal (edge g332) 7 :=
  LeafCertificates.relabel g332 PortPilot.g53 ([6, 2, 3, 4, 5, 0, 1]).get false (by decide) (by decide) (by exact @PortPilot.boundg53) (by decide)

def g331p1 : Rule (edge g331) :=
  labelled_rule g331 g332 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6]).get
    7 1 (by exact @boundg332) (by exact @boundg13) (by decide) (by decide)

def g333 : Edges 8 := [(0,1), (0,6), (1,5), (6,7)]

theorem boundg333 : Universal (edge g333) 8 :=
  LeafCertificates.relabel g333 g285 ([0, 1, 4, 5, 6, 2, 3, 7]).get false (by decide) (by decide) (by exact @boundg285) (by decide)

def g331p2 : Rule (edge g331) :=
  labelled_rule g331 g3 g333 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg3) (by exact @boundg333) (by decide) (by decide)

def g331p3 : Rule (edge g331) :=
  labelled_rule g331 g305 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 0 (by exact @boundg305) (by exact @boundg3) (by decide) (by decide)

theorem boundg331 : Universal (edge g331) 13 :=
  ScoreSeed.by_scores ([g331p1, g331p2, g331p3] : List (Rule (edge g331))).get 13 6 7 (by decide) middle34

theorem boundg330 : Universal (edge g330) 13 :=
  combine_pieces g330 g331 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8]).get
    13 3 (by exact @boundg331) (by exact @boundg26) (by decide) (by decide)

def g300p8 : Rule (edge g300) :=
  labelled_rule g300 g13 g330 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inr (.inl 11)]).get
    1 13 (by exact @boundg13) (by exact @boundg330) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 24 :=
  ScoreSeed.by_scores ([g300p2, g300p1, g300p3, g300p8] : List (Rule (edge g300))).get 24 10 12 (by decide) middle27

def g281p3 : Rule (edge g281) :=
  labelled_rule g281 g300 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg300) (by exact @boundg3) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 26 :=
  ScoreSeed.by_scores ([g281p2, g281p8, g281p3] : List (Rule (edge g281))).get 26 11 13 (by decide) middle23

noncomputable def site028385210v15 : LeafCertificates.Entry :=
  ⟨"c16-028385210",PortBatch.entry028385210.tree,15,false,10,LeafCertificates.tail PortBatch.entry028385210.tree 15 false g281 26 10
    (by exact @PortBatch.case028385210) (by exact @boundg281) (by decide) {15,0}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites

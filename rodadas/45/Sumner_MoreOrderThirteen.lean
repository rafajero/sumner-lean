import Sumner_TwoParentBranch

namespace SumnerLocal.ThreeArmBounds.Pivot.MoreThirteen
open SinkExtension

def g0 : Edges 13 := [(0,1), (0,2), (0,5), (1,6), (1,7), (1,8), (2,9), (3,0), (4,0), (10,9), (11,9), (12,9)]
def g1 : Edges 2 := []
theorem boundg1 : Universal (edge g1) 2 :=
  linear g1 ([0, 1]).get (by decide) (by decide)

def g2 : Edges 10 := [(0,3), (0,4), (0,5), (1,6), (7,6), (8,6), (9,6)]
def g3 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]
def g4 : Edges 4 := []
theorem boundg4 : Universal (edge g4) 4 :=
  linear g4 ([0, 1, 2, 3]).get (by decide) (by decide)

def g5 : Edges 0 := []
theorem boundg5 : Universal (edge g5) 0 :=
  linear g5 ([]).get (by decide) (by decide)

def g3at1 : Rule (edge g3) :=
  labelled_rule g3 g4 g5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg4) (by exact @boundg5) (by decide) (by decide)

theorem boundg3 : Universal (edge g3) 8 :=
  single g3at1

def g6 : Edges 5 := [(0,2), (0,3), (0,4)]
def g7 : Edges 4 := [(0,1), (0,2), (0,3)]
def g8 : Edges 3 := []
theorem boundg8 : Universal (edge g8) 3 :=
  linear g8 ([0, 1, 2]).get (by decide) (by decide)

def g7at0 : Rule (edge g7) :=
  labelled_rule g7 g5 g8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg5) (by exact @boundg8) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 6 :=
  single g7at0

def g9 : Edges 1 := []
theorem boundg9 : Universal (edge g9) 1 :=
  linear g9 ([0]).get (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  combine_pieces g6 g7 g9 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 11 :=
  combine_pieces g2 g3 g6 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @boundg3) (by exact @boundg6) (by decide) (by decide)

def g0at0 : Rule (edge g0) :=
  labelled_rule g0 g1 g2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 11 (by exact @boundg1) (by exact @boundg2) (by decide) (by decide)

def g10 : Edges 6 := [(0,2), (3,2), (4,2), (5,2)]
theorem boundg10 : Universal (edge g10) 8 :=
  combine_pieces g10 g3 g9 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg3) (by exact @boundg9) (by decide) (by decide)

private def labels2 : Fin 13 → TwoParents.Nodes (Bool ⊕ Fin 6) 2 3 :=
  ([.inl (.inl false), .inl (.inl true), .inl (.inr 0), .inr (.inl 0), .inr (.inl 1), .inl (.inr 1), .inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inl (.inr 5)]).get
theorem case02 : Universal (edge g0) 24 :=
  TwoParents.by_degree_window (edge g10) (edge g0) 8 2 3 24 2 9 (by exact @boundg10) g0at0
    ⟨labels2,(by decide : ∀ i j,labels2 i=labels2 j → i=j)⟩ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def g11 : Edges 13 := [(0,4), (0,5), (1,0), (2,0), (3,0), (6,1), (7,1), (8,1), (9,2), (9,10), (9,11), (9,12)]
private def back2 : Fin 13 → Fin 13 := ([0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11, 12]).get
theorem case04 : Universal (edge g11) 24 := by
  intro V _ R ht room
  obtain ⟨g,h⟩ := case02 (fun u v => R v u) (tournament_reverse ht) room
  let e : Fin 13 ↪ Fin 13 := ⟨back2,(by decide : ∀ i j,back2 i=back2 j → i=j)⟩
  have arc : ∀ i j,edge g11 i j → edge g0 (back2 j) (back2 i) := by decide
  exact ⟨e.trans g,fun i j ij => h _ _ (arc i j ij)⟩

def g12 : Edges 13 := [(0,2), (0,3), (0,4), (0,5), (1,0), (1,6), (6,9), (7,1), (8,1), (10,9), (11,9), (12,9)]
def g13 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (5,6), (7,6), (8,6), (9,6)]
def g14 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]
def g14at0 : Rule (edge g14) :=
  labelled_rule g14 g5 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg5) (by exact @boundg4) (by decide) (by decide)

theorem boundg14 : Universal (edge g14) 8 :=
  single g14at0

theorem boundg13 : Universal (edge g13) 13 :=
  combine_pieces g13 g14 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg14) (by exact @boundg3) (by decide) (by decide)

def g12at1 : Rule (edge g12) :=
  labelled_rule g12 g1 g13 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 13 (by exact @boundg1) (by exact @boundg13) (by decide) (by decide)

private def labels3 : Fin 13 → TwoParents.Nodes (Bool ⊕ Fin 5) 2 4 :=
  ([.inl (.inl true), .inl (.inl false), .inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3), .inl (.inr 0), .inr (.inl 0), .inr (.inl 1), .inl (.inr 1), .inl (.inr 2), .inl (.inr 3), .inl (.inr 4)]).get
theorem case03 : Universal (edge g12) 24 :=
  TwoParents.by_degree_window (edge g3) (edge g12) 8 2 4 24 2 9 (by exact @boundg3) g12at1
    ⟨labels3,(by decide : ∀ i j,labels3 i=labels3 j → i=j)⟩ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def g15 : Edges 13 := [(0,1), (1,7), (1,8), (2,0), (3,0), (4,0), (5,0), (6,1), (9,6), (9,10), (9,11), (9,12)]
private def back3 : Fin 13 → Fin 13 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
theorem case06 : Universal (edge g15) 24 := by
  intro V _ R ht room
  obtain ⟨g,h⟩ := case03 (fun u v => R v u) (tournament_reverse ht) room
  let e : Fin 13 ↪ Fin 13 := ⟨back3,(by decide : ∀ i j,back3 i=back3 j → i=j)⟩
  have arc : ∀ i j,edge g15 i j → edge g12 (back3 j) (back3 i) := by decide
  exact ⟨e.trans g,fun i j ij => h _ _ (arc i j ij)⟩

end SumnerLocal.ThreeArmBounds.Pivot.MoreThirteen

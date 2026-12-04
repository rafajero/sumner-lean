import Sumner_RepeatLeaf

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafTrials
open SinkExtension

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def g0 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0)]
def g1 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11)]
def g2 : Edges 6 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
def g3 : Edges 0 := []
theorem boundg3 : Universal (edge g3) 0 :=
  linear g3 ([]).get (by decide) (by decide)

def g4 : Edges 5 := []
theorem boundg4 : Universal (edge g4) 5 :=
  linear g4 ([0, 1, 2, 3, 4]).get (by decide) (by decide)

def g2at0 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 10 :=
  single g2at0

def g5 : Edges 9 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
def g6 : Edges 3 := []
theorem boundg6 : Universal (edge g6) 3 :=
  linear g6 ([0, 1, 2]).get (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 10 :=
  combine_pieces g5 g2 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @boundg2) (by exact @boundg6) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 16 :=
  combine_pieces g1 g2 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    10 10 (by exact @boundg2) (by exact @boundg5) (by decide) (by decide)

def g0at0 : Rule (edge g0) :=
  labelled_rule g0 g1 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg1) (by exact @boundg3) (by decide) (by decide)

def g7 : Edges 15 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0)]
def g8 : Edges 10 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0)]
def g9 : Edges 9 := [(6,0), (7,0), (8,0)]
def g10 : Edges 4 := [(1,0), (2,0), (3,0)]
def g10at0 : Rule (edge g10) :=
  labelled_rule g10 g6 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg6) (by exact @boundg3) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 6 :=
  single g10at0

theorem boundg9 : Universal (edge g9) 9 :=
  combine_pieces g9 g10 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @boundg10) (by exact @boundg4) (by decide) (by decide)

def g8at1 : Rule (edge g8) :=
  labelled_rule g8 g3 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg3) (by exact @boundg9) (by decide) (by decide)

theorem boundg8 : Universal (edge g8) 18 :=
  single g8at1

theorem boundg7 : Universal (edge g7) 18 :=
  combine_pieces g7 g8 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 5 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

def g0at1 : Rule (edge g0) :=
  labelled_rule g0 g3 g7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

private noncomputable def rootoriginal_in_30 : Rooting (edge g0) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩
theorem original_in_30 : Universal (edge g0) 30 :=
  LeafStep.with_reserve (by decide) rootoriginal_in_30 {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g0at0 g0at1 (by decide) (by decide) (by decide) (by decide)

def g11 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0)]
def g12 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11)]
def g13 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
def g14 : Edges 4 := []
theorem boundg14 : Universal (edge g14) 4 :=
  linear g14 ([0, 1, 2, 3]).get (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 10 :=
  combine_pieces g13 g2 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg2) (by exact @boundg14) (by decide) (by decide)

theorem boundg12 : Universal (edge g12) 16 :=
  combine_pieces g12 g2 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 10 (by exact @boundg2) (by exact @boundg13) (by decide) (by decide)

def g11at0 : Rule (edge g11) :=
  labelled_rule g11 g12 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    16 0 (by exact @boundg12) (by exact @boundg3) (by decide) (by decide)

def g15 : Edges 16 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0)]
def g16 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,0)]
def g16at0 : Rule (edge g16) :=
  labelled_rule g16 g13 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg13) (by exact @boundg3) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 20 :=
  single g16at0

theorem boundg15 : Universal (edge g15) 20 :=
  combine_pieces g15 g16 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 5 (by exact @boundg16) (by exact @boundg4) (by decide) (by decide)

def g11at1 : Rule (edge g11) :=
  labelled_rule g11 g3 g15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg15) (by decide) (by decide)

private noncomputable def rootstage1rep0In : Rooting (edge g11) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep0In : Universal (edge g11) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep0In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g11at0 g11at1 (by decide) (by decide) (by decide) (by decide)

def g17 : Edges 17 := [(0,16), (1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0)]
def g18 : Edges 1 := []
theorem boundg18 : Universal (edge g18) 1 :=
  linear g18 ([0]).get (by decide) (by decide)

def g17at0 : Rule (edge g17) :=
  labelled_rule g17 g1 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inl 0)]).get
    16 1 (by exact @boundg1) (by exact @boundg18) (by decide) (by decide)

def g19 : Edges 16 := [(0,15), (1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0)]
def g20 : Edges 14 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7), (5,8), (5,9), (5,10)]
def g21 : Edges 8 := [(0,1), (0,2), (0,3), (0,4)]
def g22 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]
def g22at0 : Rule (edge g22) :=
  labelled_rule g22 g3 g14 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg3) (by exact @boundg14) (by decide) (by decide)

theorem boundg22 : Universal (edge g22) 8 :=
  single g22at0

theorem boundg21 : Universal (edge g21) 8 :=
  combine_pieces g21 g22 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg22) (by exact @boundg6) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 14 :=
  combine_pieces g20 g2 g21 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 5, .inr 6, .inr 7]).get
    10 8 (by exact @boundg2) (by exact @boundg21) (by decide) (by decide)

def g19at0 : Rule (edge g19) :=
  labelled_rule g19 g20 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inr (.inl 0)]).get
    14 1 (by exact @boundg20) (by exact @boundg18) (by decide) (by decide)

theorem boundg19 : Universal (edge g19) 29 :=
  single g19at0

def g17at2 : Rule (edge g17) :=
  labelled_rule g17 g19 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    29 0 (by exact @boundg19) (by exact @boundg3) (by decide) (by decide)

theorem stage1rep0Out : Universal (edge g17) 32 :=
  by_window ([g17at0, g17at2] : List (Rule (edge g17))).get 32 16 0 (by decide) (by decide)

def g23 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,1)]
def g24 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (15,0)]
def g25 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,0)]
def g25at0 : Rule (edge g25) :=
  labelled_rule g25 g18 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg18) (by exact @boundg4) (by decide) (by decide)

theorem boundg25 : Universal (edge g25) 11 :=
  single g25at0

theorem boundg24 : Universal (edge g24) 17 :=
  combine_pieces g24 g25 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    11 10 (by exact @boundg25) (by exact @boundg5) (by decide) (by decide)

def g23at0 : Rule (edge g23) :=
  labelled_rule g23 g24 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg24) (by exact @boundg3) (by decide) (by decide)

def g26 : Edges 16 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (12,0), (13,0), (14,0), (15,1)]
def g27 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,1)]
def g27at1 : Rule (edge g27) :=
  labelled_rule g27 g18 g9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg18) (by exact @boundg9) (by decide) (by decide)

theorem boundg27 : Universal (edge g27) 19 :=
  single g27at1

theorem boundg26 : Universal (edge g26) 19 :=
  combine_pieces g26 g27 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 5 (by exact @boundg27) (by exact @boundg4) (by decide) (by decide)

def g23at7 : Rule (edge g23) :=
  labelled_rule g23 g3 g26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg3) (by exact @boundg26) (by decide) (by decide)

private noncomputable def rootstage1rep1In : Rooting (edge g23) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 1]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep1In : Universal (edge g23) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep1In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g23at0 g23at7 (by decide) (by decide) (by decide) (by decide)

def g28 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,16), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0)]
def g29 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,15), (6,7), (6,8), (6,9), (6,10), (6,11)]
def g30 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6)]
def g31 : Edges 6 := []
theorem boundg31 : Universal (edge g31) 6 :=
  linear g31 ([0, 1, 2, 3, 4, 5]).get (by decide) (by decide)

def g30at0 : Rule (edge g30) :=
  labelled_rule g30 g3 g31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg31) (by decide) (by decide)

theorem boundg30 : Universal (edge g30) 12 :=
  single g30at0

theorem boundg29 : Universal (edge g29) 17 :=
  combine_pieces g29 g30 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    12 10 (by exact @boundg30) (by exact @boundg5) (by decide) (by decide)

def g28at0 : Rule (edge g28) :=
  labelled_rule g28 g29 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg29) (by exact @boundg3) (by decide) (by decide)

def g32 : Edges 16 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0)]
theorem boundg32 : Universal (edge g32) 18 :=
  combine_pieces g32 g8 g31 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 6 (by exact @boundg8) (by exact @boundg31) (by decide) (by decide)

def g28at1 : Rule (edge g28) :=
  labelled_rule g28 g3 g32 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg32) (by decide) (by decide)

private noncomputable def rootstage1rep1Out : Rooting (edge g28) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 1]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep1Out : Universal (edge g28) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep1Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g28at0 g28at1 (by decide) (by decide) (by decide) (by decide)

def g33 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,2)]
def g34 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (15,1)]
def g35 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,1)]
def g36 : Edges 6 := [(5,0)]
def g37 : Edges 2 := [(1,0)]
theorem boundg37 : Universal (edge g37) 2 :=
  linear g37 ([1, 0]).get (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 6 :=
  combine_pieces g36 g37 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg37) (by exact @boundg14) (by decide) (by decide)

def g35at0 : Rule (edge g35) :=
  labelled_rule g35 g3 g36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg36) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  single g35at0

theorem boundg34 : Universal (edge g34) 17 :=
  combine_pieces g34 g35 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    12 10 (by exact @boundg35) (by exact @boundg5) (by decide) (by decide)

def g33at0 : Rule (edge g33) :=
  labelled_rule g33 g34 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg34) (by exact @boundg3) (by decide) (by decide)

def g38 : Edges 16 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,1)]
theorem boundg38 : Universal (edge g38) 18 :=
  combine_pieces g38 g8 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 6 (by exact @boundg8) (by exact @boundg36) (by decide) (by decide)

def g33at1 : Rule (edge g33) :=
  labelled_rule g33 g3 g38 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg38) (by decide) (by decide)

private noncomputable def rootstage1rep2In : Rooting (edge g33) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 2]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep2In : Universal (edge g33) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep2In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g33at0 g33at1 (by decide) (by decide) (by decide) (by decide)

def g39 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (2,16), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0)]
def g40 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,15), (6,7), (6,8), (6,9), (6,10), (6,11)]
def g41 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,6)]
def g42 : Edges 6 := [(0,5)]
def g43 : Edges 2 := [(0,1)]
theorem boundg43 : Universal (edge g43) 2 :=
  linear g43 ([0, 1]).get (by decide) (by decide)

theorem boundg42 : Universal (edge g42) 6 :=
  combine_pieces g42 g43 g14 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg43) (by exact @boundg14) (by decide) (by decide)

def g41at0 : Rule (edge g41) :=
  labelled_rule g41 g3 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg42) (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 12 :=
  single g41at0

theorem boundg40 : Universal (edge g40) 17 :=
  combine_pieces g40 g41 g5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    12 10 (by exact @boundg41) (by exact @boundg5) (by decide) (by decide)

def g39at0 : Rule (edge g39) :=
  labelled_rule g39 g40 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @boundg40) (by exact @boundg3) (by decide) (by decide)

def g44 : Edges 16 := [(1,15), (6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0)]
theorem boundg44 : Universal (edge g44) 18 :=
  combine_pieces g44 g8 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    18 6 (by exact @boundg8) (by exact @boundg42) (by decide) (by decide)

def g39at1 : Rule (edge g39) :=
  labelled_rule g39 g3 g44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg3) (by exact @boundg44) (by decide) (by decide)

private noncomputable def rootstage1rep2Out : Rooting (edge g39) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 2]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep2Out : Universal (edge g39) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep2Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g39at0 g39at1 (by decide) (by decide) (by decide) (by decide)

def g45 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,13)]
def g46 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (15,12)]
def g47 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (9,6)]
def g48 : Edges 4 := [(3,0)]
def g49 : Edges 2 := []
theorem boundg49 : Universal (edge g49) 2 :=
  linear g49 ([0, 1]).get (by decide) (by decide)

theorem boundg48 : Universal (edge g48) 4 :=
  combine_pieces g48 g37 g49 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg37) (by exact @boundg49) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 10 :=
  combine_pieces g47 g2 g48 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg2) (by exact @boundg48) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 16 :=
  combine_pieces g46 g2 g47 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 10 (by exact @boundg2) (by exact @boundg47) (by decide) (by decide)

def g45at0 : Rule (edge g45) :=
  labelled_rule g45 g46 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    16 0 (by exact @boundg46) (by exact @boundg3) (by decide) (by decide)

def g50 : Edges 16 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,12)]
def g51 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,7)]
def g51at0 : Rule (edge g51) :=
  labelled_rule g51 g47 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg47) (by exact @boundg3) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 20 :=
  single g51at0

theorem boundg50 : Universal (edge g50) 20 :=
  combine_pieces g50 g51 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 5 (by exact @boundg51) (by exact @boundg4) (by decide) (by decide)

def g45at1 : Rule (edge g45) :=
  labelled_rule g45 g3 g50 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg50) (by decide) (by decide)

private noncomputable def rootstage1rep3In : Rooting (edge g45) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 13]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep3In : Universal (edge g45) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep3In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g45at0 g45at1 (by decide) (by decide) (by decide) (by decide)

def g52 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (13,16), (14,0), (15,0)]
def g53 : Edges 16 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (12,15)]
def g54 : Edges 10 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,9)]
def g55 : Edges 4 := [(0,3)]
theorem boundg55 : Universal (edge g55) 4 :=
  combine_pieces g55 g43 g49 ([.inl 0, .inr 0, .inr 1, .inl 1]).get
    2 2 (by exact @boundg43) (by exact @boundg49) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 10 :=
  combine_pieces g54 g2 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @boundg2) (by exact @boundg55) (by decide) (by decide)

theorem boundg53 : Universal (edge g53) 16 :=
  combine_pieces g53 g2 g54 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 10 (by exact @boundg2) (by exact @boundg54) (by decide) (by decide)

def g52at0 : Rule (edge g52) :=
  labelled_rule g52 g53 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    16 0 (by exact @boundg53) (by exact @boundg3) (by decide) (by decide)

def g56 : Edges 16 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (12,15), (13,0), (14,0)]
def g57 : Edges 11 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,10), (8,0), (9,0)]
def g57at0 : Rule (edge g57) :=
  labelled_rule g57 g54 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg54) (by exact @boundg3) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 20 :=
  single g57at0

theorem boundg56 : Universal (edge g56) 20 :=
  combine_pieces g56 g57 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 5 (by exact @boundg57) (by exact @boundg4) (by decide) (by decide)

def g52at1 : Rule (edge g52) :=
  labelled_rule g52 g3 g56 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg3) (by exact @boundg56) (by decide) (by decide)

private noncomputable def rootstage1rep3Out : Rooting (edge g52) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 13]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage1rep3Out : Universal (edge g52) 32 :=
  LeafStep.with_reserve (by decide) rootstage1rep3Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g52at0 g52at1 (by decide) (by decide) (by decide) (by decide)

noncomputable def gen1 (i : Fin 4) (b : Bool) : Edges 17 :=
  let g := ([(g11, g17), (g23, g28), (g33, g39), (g45, g52)] : List (Edges 17 × Edges 17)).get i
  if b then g.2 else g.1
private theorem cert1 (i : Fin 4) (b : Bool) : Universal (edge (gen1 i b)) 32 := by
  intro V _ R ht room
  have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> cases b
  · exact stage1rep0In R ht room
  · exact stage1rep0Out R ht room
  · exact stage1rep1In R ht room
  · exact stage1rep1Out R ht room
  · exact stage1rep2In R ht room
  · exact stage1rep2Out R ht room
  · exact stage1rep3In R ht room
  · exact stage1rep3Out R ht room

private noncomputable def orbit1 : Fin 16 → Fin 4 := ([0, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 3, 3, 3] : List (Fin 4)).get
private noncomputable def permutation1 (p : Fin 16) : Fin 16 → Fin 17 :=
  let rows : List (Fin 16 → Fin 17) := [
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 3, 2, 4, 5, 6, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 4, 3, 2, 5, 6, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 5, 3, 4, 2, 6, 13, 14, 15] : List (Fin 17)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 6, 3, 4, 5, 2, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 17)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15] : List (Fin 17)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 14, 13] : List (Fin 17)).get]
  rows.get p
private noncomputable def map1 (p : Fin 16) : Option (Fin 16) → Fin 17 :=
  fun v => v.elim (Fin.last 16) (permutation1 p)
private theorem inject1 : ∀ p u v, map1 p u=map1 p v → u=v := by decide
private theorem checkOld1 : ∀ p b, g0.all (fun a => decide (edge (gen1 (orbit1 p) b)
    (map1 p (some a.1)) (map1 p (some a.2)))) = true := by decide
private theorem old1 (p b) (a) (ha : a ∈ g0) : edge (gen1 (orbit1 p) b)
    (map1 p (some a.1)) (map1 p (some a.2)) :=
  of_decide_eq_true (List.all_eq_true.mp (checkOld1 p b) a ha)
private theorem leaf1 : ∀ p b, MixedBrooms.Attachment.Graft.orient (edge (gen1 (orbit1 p) b)) b
    (map1 p (some p)) (map1 p none) := by unfold MixedBrooms.Attachment.Graft.orient; decide
abbrev seed16 := g0
theorem extensions16 (p : Fin 16) (b : Bool) :
    Universal (LeafStep.Child (edge seed16) p b) 32 := by
  exact @LeafStep.labelled 16 32 g0 p b (gen1 (orbit1 p) b) (map1 p)
    (inject1 p) (old1 p b) (leaf1 p b) (by exact @cert1 (orbit1 p) b)

def g58 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0), (17,0)]
def g59 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11)]
def g60 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (0,5)]
theorem boundg60 : Universal (edge g60) 11 :=
  combine_pieces g60 g2 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 5 (by exact @boundg2) (by exact @boundg4) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 17 :=
  combine_pieces g59 g2 g60 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    10 11 (by exact @boundg2) (by exact @boundg60) (by decide) (by decide)

def g58at0 : Rule (edge g58) :=
  labelled_rule g58 g59 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg59) (by exact @boundg3) (by decide) (by decide)

def g61 : Edges 17 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0), (16,0)]
def g62 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,0), (11,0)]
def g62at0 : Rule (edge g62) :=
  labelled_rule g62 g60 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg60) (by exact @boundg3) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 22 :=
  single g62at0

theorem boundg61 : Universal (edge g61) 22 :=
  combine_pieces g61 g62 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 5 (by exact @boundg62) (by exact @boundg4) (by decide) (by decide)

def g58at1 : Rule (edge g58) :=
  labelled_rule g58 g3 g61 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg3) (by exact @boundg61) (by decide) (by decide)

private noncomputable def rootstage2rep0In : Rooting (edge g58) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep0In : Universal (edge g58) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep0In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g58at0 g58at1 (by decide) (by decide) (by decide) (by decide)

def g63 : Edges 18 := [(0,17), (1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0)]
def g63at0 : Rule (edge g63) :=
  labelled_rule g63 g12 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inr (.inl 0)]).get
    16 1 (by exact @boundg12) (by exact @boundg18) (by decide) (by decide)

def g64 : Edges 17 := [(0,16), (1,0), (1,2), (1,3), (1,4), (1,5), (6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0)]
def g65 : Edges 15 := [(0,1), (0,2), (0,3), (0,4), (5,6), (5,7), (5,8), (5,9), (5,10)]
theorem boundg65 : Universal (edge g65) 15 :=
  combine_pieces g65 g22 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 10 (by exact @boundg22) (by exact @boundg13) (by decide) (by decide)

def g64at0 : Rule (edge g64) :=
  labelled_rule g64 g65 g18 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inr (.inl 0)]).get
    15 1 (by exact @boundg65) (by exact @boundg18) (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 31 :=
  single g64at0

def g63at2 : Rule (edge g63) :=
  labelled_rule g63 g64 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    31 0 (by exact @boundg64) (by exact @boundg3) (by decide) (by decide)

theorem stage2rep0Out : Universal (edge g63) 34 :=
  by_window ([g63at0, g63at2] : List (Rule (edge g63))).get 34 17 0 (by decide) (by decide)

def g66 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0), (17,1)]
def g67 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (16,0)]
theorem boundg67 : Universal (edge g67) 17 :=
  combine_pieces g67 g25 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 6]).get
    11 10 (by exact @boundg25) (by exact @boundg13) (by decide) (by decide)

def g66at0 : Rule (edge g66) :=
  labelled_rule g66 g67 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg67) (by exact @boundg3) (by decide) (by decide)

def g68 : Edges 17 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (12,0), (13,0), (14,0), (15,0), (16,1)]
def g69 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,0), (11,1)]
def g70 : Edges 10 := [(6,0), (7,0), (8,0), (9,0)]
def g71 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]
def g71at0 : Rule (edge g71) :=
  labelled_rule g71 g14 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg14) (by exact @boundg3) (by decide) (by decide)

theorem boundg71 : Universal (edge g71) 8 :=
  single g71at0

theorem boundg70 : Universal (edge g70) 10 :=
  combine_pieces g70 g71 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 5 (by exact @boundg71) (by exact @boundg4) (by decide) (by decide)

def g69at1 : Rule (edge g69) :=
  labelled_rule g69 g18 g70 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg18) (by exact @boundg70) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 21 :=
  single g69at1

theorem boundg68 : Universal (edge g68) 21 :=
  combine_pieces g68 g69 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 5 (by exact @boundg69) (by exact @boundg4) (by decide) (by decide)

def g66at7 : Rule (edge g66) :=
  labelled_rule g66 g3 g68 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @boundg3) (by exact @boundg68) (by decide) (by decide)

private noncomputable def rootstage2rep1In : Rooting (edge g66) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 1]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep1In : Universal (edge g66) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep1In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g66at0 g66at7 (by decide) (by decide) (by decide) (by decide)

def g72 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (1,17), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0)]
def g73 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,16), (6,7), (6,8), (6,9), (6,10), (6,11)]
theorem boundg73 : Universal (edge g73) 17 :=
  combine_pieces g73 g30 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 6]).get
    12 10 (by exact @boundg30) (by exact @boundg13) (by decide) (by decide)

def g72at0 : Rule (edge g72) :=
  labelled_rule g72 g73 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg73) (by exact @boundg3) (by decide) (by decide)

def g74 : Edges 17 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0)]
theorem boundg74 : Universal (edge g74) 20 :=
  combine_pieces g74 g16 g31 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 5]).get
    20 6 (by exact @boundg16) (by exact @boundg31) (by decide) (by decide)

def g72at1 : Rule (edge g72) :=
  labelled_rule g72 g3 g74 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg74) (by decide) (by decide)

private noncomputable def rootstage2rep1Out : Rooting (edge g72) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 1]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep1Out : Universal (edge g72) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep1Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g72at0 g72at1 (by decide) (by decide) (by decide) (by decide)

def g75 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0), (17,2)]
def g76 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (16,1)]
theorem boundg76 : Universal (edge g76) 17 :=
  combine_pieces g76 g35 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 6]).get
    12 10 (by exact @boundg35) (by exact @boundg13) (by decide) (by decide)

def g75at0 : Rule (edge g75) :=
  labelled_rule g75 g76 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg76) (by exact @boundg3) (by decide) (by decide)

def g77 : Edges 17 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0), (16,1)]
theorem boundg77 : Universal (edge g77) 20 :=
  combine_pieces g77 g16 g36 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 5]).get
    20 6 (by exact @boundg16) (by exact @boundg36) (by decide) (by decide)

def g75at1 : Rule (edge g75) :=
  labelled_rule g75 g3 g77 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg77) (by decide) (by decide)

private noncomputable def rootstage2rep2In : Rooting (edge g75) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 2]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep2In : Universal (edge g75) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep2In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g75at0 g75at1 (by decide) (by decide) (by decide) (by decide)

def g78 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (2,17), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0)]
def g79 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,16), (6,7), (6,8), (6,9), (6,10), (6,11)]
theorem boundg79 : Universal (edge g79) 17 :=
  combine_pieces g79 g41 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 6]).get
    12 10 (by exact @boundg41) (by exact @boundg13) (by decide) (by decide)

def g78at0 : Rule (edge g78) :=
  labelled_rule g78 g79 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg79) (by exact @boundg3) (by decide) (by decide)

def g80 : Edges 17 := [(1,16), (6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0)]
theorem boundg80 : Universal (edge g80) 20 :=
  combine_pieces g80 g16 g42 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 5]).get
    20 6 (by exact @boundg16) (by exact @boundg42) (by decide) (by decide)

def g78at1 : Rule (edge g78) :=
  labelled_rule g78 g3 g80 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg3) (by exact @boundg80) (by decide) (by decide)

private noncomputable def rootstage2rep2Out : Rooting (edge g78) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 2]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep2Out : Universal (edge g78) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep2Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g78at0 g78at1 (by decide) (by decide) (by decide) (by decide)

def g81 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (14,0), (15,0), (16,0), (17,13)]
def g82 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (16,12)]
def g83 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (0,5), (10,6)]
def g84 : Edges 5 := [(4,0)]
theorem boundg84 : Universal (edge g84) 5 :=
  combine_pieces g84 g37 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg37) (by exact @boundg6) (by decide) (by decide)

theorem boundg83 : Universal (edge g83) 11 :=
  combine_pieces g83 g2 g84 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 5 (by exact @boundg2) (by exact @boundg84) (by decide) (by decide)

theorem boundg82 : Universal (edge g82) 17 :=
  combine_pieces g82 g2 g83 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    10 11 (by exact @boundg2) (by exact @boundg83) (by decide) (by decide)

def g81at0 : Rule (edge g81) :=
  labelled_rule g81 g82 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg82) (by exact @boundg3) (by decide) (by decide)

def g85 : Edges 17 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (13,0), (14,0), (15,0), (16,12)]
def g86 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (8,0), (9,0), (10,0), (11,7)]
def g86at0 : Rule (edge g86) :=
  labelled_rule g86 g83 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg83) (by exact @boundg3) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 22 :=
  single g86at0

theorem boundg85 : Universal (edge g85) 22 :=
  combine_pieces g85 g86 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 5 (by exact @boundg86) (by exact @boundg4) (by decide) (by decide)

def g81at1 : Rule (edge g81) :=
  labelled_rule g81 g3 g85 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg3) (by exact @boundg85) (by decide) (by decide)

private noncomputable def rootstage2rep3In : Rooting (edge g81) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 13]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep3In : Universal (edge g81) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep3In {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g81at0 g81at1 (by decide) (by decide) (by decide) (by decide)

def g87 : Edges 18 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,8), (7,9), (7,10), (7,11), (7,12), (13,0), (13,17), (14,0), (15,0), (16,0)]
def g88 : Edges 17 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,7), (6,8), (6,9), (6,10), (6,11), (12,16)]
def g89 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (0,5), (6,10)]
def g90 : Edges 5 := [(0,4)]
theorem boundg90 : Universal (edge g90) 5 :=
  combine_pieces g90 g43 g6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1]).get
    2 3 (by exact @boundg43) (by exact @boundg6) (by decide) (by decide)

theorem boundg89 : Universal (edge g89) 11 :=
  combine_pieces g89 g2 g90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 5 (by exact @boundg2) (by exact @boundg90) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 17 :=
  combine_pieces g88 g2 g89 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    10 11 (by exact @boundg2) (by exact @boundg89) (by decide) (by decide)

def g87at0 : Rule (edge g87) :=
  labelled_rule g87 g88 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    17 0 (by exact @boundg88) (by exact @boundg3) (by decide) (by decide)

def g91 : Edges 17 := [(6,0), (6,7), (6,8), (6,9), (6,10), (6,11), (12,0), (12,16), (13,0), (14,0), (15,0)]
def g92 : Edges 12 := [(1,0), (1,2), (1,3), (1,4), (1,5), (1,6), (7,0), (7,11), (8,0), (9,0), (10,0)]
def g92at0 : Rule (edge g92) :=
  labelled_rule g92 g89 g3 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @boundg89) (by exact @boundg3) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 22 :=
  single g92at0

theorem boundg91 : Universal (edge g91) 22 :=
  combine_pieces g91 g92 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 5 (by exact @boundg92) (by exact @boundg4) (by decide) (by decide)

def g87at1 : Rule (edge g87) :=
  labelled_rule g87 g3 g91 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @boundg3) (by exact @boundg91) (by decide) (by decide)

private noncomputable def rootstage2rep3Out : Rooting (edge g87) :=
  ⟨7,([7, 0, 1, 1, 1, 1, 1, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 13]).get,([1, 2, 3, 3, 3, 3, 3, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]).get,rfl,by decide,by decide,by decide⟩
theorem stage2rep3Out : Universal (edge g87) 34 :=
  LeafStep.with_reserve (by decide) rootstage2rep3Out {8, 9, 10, 11, 12} true (by decide) (by decide)
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)
    g87at0 g87at1 (by decide) (by decide) (by decide) (by decide)

noncomputable def gen2 (i : Fin 4) (b : Bool) : Edges 18 :=
  let g := ([(g58, g63), (g66, g72), (g75, g78), (g81, g87)] : List (Edges 18 × Edges 18)).get i
  if b then g.2 else g.1
private theorem cert2 (i : Fin 4) (b : Bool) : Universal (edge (gen2 i b)) 34 := by
  intro V _ R ht room
  have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> cases b
  · exact stage2rep0In R ht room
  · exact stage2rep0Out R ht room
  · exact stage2rep1In R ht room
  · exact stage2rep1Out R ht room
  · exact stage2rep2In R ht room
  · exact stage2rep2Out R ht room
  · exact stage2rep3In R ht room
  · exact stage2rep3Out R ht room

private noncomputable def orbit2 : Fin 17 → Fin 4 := ([0, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3] : List (Fin 4)).get
private noncomputable def permutation2 (p : Fin 17) : Fin 17 → Fin 18 :=
  let rows : List (Fin 17 → Fin 18) := [
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 3, 2, 4, 5, 6, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 4, 3, 2, 5, 6, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 5, 3, 4, 2, 6, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 7, 8, 9, 10, 11, 12, 1, 6, 3, 4, 5, 2, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 14, 13, 16] : List (Fin 18)).get,
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 14, 15, 13] : List (Fin 18)).get]
  rows.get p
private noncomputable def map2 (p : Fin 17) : Option (Fin 17) → Fin 18 :=
  fun v => v.elim (Fin.last 17) (permutation2 p)
private theorem inject2 : ∀ p u v, map2 p u=map2 p v → u=v := by decide
private theorem checkOld2 : ∀ p b, g11.all (fun a => decide (edge (gen2 (orbit2 p) b)
    (map2 p (some a.1)) (map2 p (some a.2)))) = true := by decide
private theorem old2 (p b) (a) (ha : a ∈ g11) : edge (gen2 (orbit2 p) b)
    (map2 p (some a.1)) (map2 p (some a.2)) :=
  of_decide_eq_true (List.all_eq_true.mp (checkOld2 p b) a ha)
private theorem leaf2 : ∀ p b, MixedBrooms.Attachment.Graft.orient (edge (gen2 (orbit2 p) b)) b
    (map2 p (some p)) (map2 p none) := by unfold MixedBrooms.Attachment.Graft.orient; decide
abbrev seed17 := g11
theorem extensions17 (p : Fin 17) (b : Bool) :
    Universal (LeafStep.Child (edge seed17) p b) 34 := by
  exact @LeafStep.labelled 17 34 g11 p b (gen2 (orbit2 p) b) (map2 p)
    (inject2 p) (old2 p b) (leaf2 p b) (by exact @cert2 (orbit2 p) b)

end SumnerLocal.ThreeArmBounds.Pivot.LeafTrials

import Sumner_DeferredTwelve

namespace SumnerLocal.ThreeArmBounds.Pivot.DeferredCases
open SinkExtension

/- Generated from the labelled arc lists in round 38. -/

def g0 : Edges 12 := [(0,1), (2,0), (3,0), (4,0), (5,1), (5,7), (5,8), (6,1), (7,9), (7,10), (7,11)]
def g1 : Edges 11 := [(1,0), (2,0), (3,0), (4,6), (4,7), (6,8), (6,9), (6,10)]
def g2 : Edges 6 := [(0,1), (0,2), (1,3), (1,4), (1,5)]
def g3 : Edges 2 := [(0,1)]
theorem boundg3 : Universal (edge g3) 2 :=
  linear g3 ([0, 1]).get (by decide) (by decide)

def g4 : Edges 3 := []
theorem boundg4 : Universal (edge g4) 3 :=
  linear g4 ([0, 1, 2]).get (by decide) (by decide)

def g2at1 : Rule (edge g2) :=
  labelled_rule g2 g3 g4 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    2 3 (by exact @boundg3) (by exact @boundg4) (by decide) (by decide)

theorem boundg2 : Universal (edge g2) 9 :=
  single g2at1

def g5 : Edges 5 := [(1,0), (2,0), (3,0)]
def g6 : Edges 4 := [(1,0), (2,0), (3,0)]
def g7 : Edges 0 := []
theorem boundg7 : Universal (edge g7) 0 :=
  linear g7 ([]).get (by decide) (by decide)

def g6at0 : Rule (edge g6) :=
  labelled_rule g6 g4 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 0 (by exact @boundg4) (by exact @boundg7) (by decide) (by decide)

theorem boundg6 : Universal (edge g6) 6 :=
  single g6at0

def g8 : Edges 1 := []
theorem boundg8 : Universal (edge g8) 1 :=
  linear g8 ([0]).get (by decide) (by decide)

theorem boundg5 : Universal (edge g5) 6 :=
  combine_pieces g5 g6 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0]).get
    6 1 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg1 : Universal (edge g1) 12 :=
  combine_pieces g1 g2 g5 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 6 (by exact @boundg2) (by exact @boundg5) (by decide) (by decide)

def g0at1 : Rule (edge g0) :=
  labelled_rule g0 g1 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg1) (by exact @boundg7) (by decide) (by decide)

def g9 : Edges 11 := [(0,1), (2,0), (3,0), (4,0), (5,1), (6,8), (6,9), (6,10)]
def g10 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,1)]
def g11 : Edges 2 := [(1,0)]
theorem boundg11 : Universal (edge g11) 2 :=
  linear g11 ([1, 0]).get (by decide) (by decide)

def g10at0 : Rule (edge g10) :=
  labelled_rule g10 g4 g11 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 9 :=
  single g10at0

def g12 : Edges 5 := [(0,2), (0,3), (0,4)]
def g13 : Edges 4 := [(0,1), (0,2), (0,3)]
def g13at0 : Rule (edge g13) :=
  labelled_rule g13 g7 g4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg7) (by exact @boundg4) (by decide) (by decide)

theorem boundg13 : Universal (edge g13) 6 :=
  single g13at0

theorem boundg12 : Universal (edge g12) 6 :=
  combine_pieces g12 g13 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg13) (by exact @boundg8) (by decide) (by decide)

theorem boundg9 : Universal (edge g9) 12 :=
  combine_pieces g9 g10 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 6 (by exact @boundg10) (by exact @boundg12) (by decide) (by decide)

def g0at5 : Rule (edge g0) :=
  labelled_rule g0 g7 g9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg9) (by decide) (by decide)

noncomputable def root03 : Rooting (edge g0) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 1, 5, 5, 7, 7, 7]).get,
    ([0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 3, with the original twelve labels. -/
theorem case03 : Universal (edge g0) 22 :=
  Deferred.twelve root03 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g0at1 g0at5 (by decide) (by decide) (by decide) (by decide)

def g14 : Edges 12 := [(0,2), (0,3), (0,4), (0,5), (1,0), (1,6), (7,6), (8,6), (9,7), (10,7), (11,7)]
def g15 : Edges 11 := [(0,2), (0,3), (0,4), (0,5), (1,0), (8,6), (9,6), (10,6)]
def g16 : Edges 6 := [(0,2), (0,3), (0,4), (0,5), (1,0)]
def g17 : Edges 4 := []
theorem boundg17 : Universal (edge g17) 4 :=
  linear g17 ([0, 1, 2, 3]).get (by decide) (by decide)

def g16at0 : Rule (edge g16) :=
  labelled_rule g16 g8 g17 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    1 4 (by exact @boundg8) (by exact @boundg17) (by decide) (by decide)

theorem boundg16 : Universal (edge g16) 9 :=
  single g16at0

def g18 : Edges 5 := [(2,0), (3,0), (4,0)]
theorem boundg18 : Universal (edge g18) 6 :=
  combine_pieces g18 g6 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3]).get
    6 1 (by exact @boundg6) (by exact @boundg8) (by decide) (by decide)

theorem boundg15 : Universal (edge g15) 12 :=
  combine_pieces g15 g16 g18 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 6 (by exact @boundg16) (by exact @boundg18) (by decide) (by decide)

def g14at6 : Rule (edge g14) :=
  labelled_rule g14 g15 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg15) (by exact @boundg7) (by decide) (by decide)

def g19 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (6,5), (7,5), (8,6), (9,6), (10,6)]
def g20 : Edges 5 := [(0,1), (0,2), (0,3), (0,4)]
def g20at0 : Rule (edge g20) :=
  labelled_rule g20 g7 g17 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg7) (by exact @boundg17) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 8 :=
  single g20at0

def g21 : Edges 6 := [(1,0), (2,0), (3,1), (4,1), (5,1)]
def g21at1 : Rule (edge g21) :=
  labelled_rule g21 g4 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0, .inl 1, .inl 2]).get
    3 2 (by exact @boundg4) (by exact @boundg11) (by decide) (by decide)

theorem boundg21 : Universal (edge g21) 9 :=
  single g21at1

theorem boundg19 : Universal (edge g19) 14 :=
  combine_pieces g19 g20 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

def g14at1 : Rule (edge g14) :=
  labelled_rule g14 g7 g19 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg7) (by exact @boundg19) (by decide) (by decide)

noncomputable def root04 : Rooting (edge g14) :=
  ⟨0,([0, 0, 0, 0, 0, 0, 1, 6, 6, 7, 7, 7]).get,
    ([0, 1, 1, 1, 1, 1, 2, 3, 3, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 4, with the original twelve labels. -/
theorem case04 : Universal (edge g14) 22 :=
  Deferred.twelve root04 {2, 3, 4} true (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g14at6 g14at1 (by decide) (by decide) (by decide) (by decide)

def g22 : Edges 12 := [(0,1), (2,0), (3,0), (4,0), (5,0), (6,1), (6,7), (6,8), (7,9), (7,10), (7,11)]
def g23 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (5,6), (5,7), (6,8), (6,9), (6,10)]
def g24 : Edges 5 := [(1,0), (2,0), (3,0), (4,0)]
def g24at0 : Rule (edge g24) :=
  labelled_rule g24 g17 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg17) (by exact @boundg7) (by decide) (by decide)

theorem boundg24 : Universal (edge g24) 8 :=
  single g24at0

theorem boundg23 : Universal (edge g23) 14 :=
  combine_pieces g23 g24 g2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @boundg24) (by exact @boundg2) (by decide) (by decide)

def g22at1 : Rule (edge g22) :=
  labelled_rule g22 g23 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg23) (by exact @boundg7) (by decide) (by decide)

def g25 : Edges 11 := [(0,1), (2,0), (3,0), (4,0), (5,0), (6,8), (6,9), (6,10)]
def g26 : Edges 6 := [(0,1), (2,0), (3,0), (4,0), (5,0)]
def g26at0 : Rule (edge g26) :=
  labelled_rule g26 g17 g8 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 1 (by exact @boundg17) (by exact @boundg8) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 9 :=
  single g26at0

theorem boundg25 : Universal (edge g25) 12 :=
  combine_pieces g25 g26 g12 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    9 6 (by exact @boundg26) (by exact @boundg12) (by decide) (by decide)

def g22at6 : Rule (edge g22) :=
  labelled_rule g22 g7 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg25) (by decide) (by decide)

noncomputable def root05 : Rooting (edge g22) :=
  ⟨0,([0, 0, 0, 0, 0, 0, 1, 6, 6, 7, 7, 7]).get,
    ([0, 1, 1, 1, 1, 1, 2, 3, 3, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 5, with the original twelve labels. -/
theorem case05 : Universal (edge g22) 22 :=
  Deferred.twelve root05 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g22at1 g22at6 (by decide) (by decide) (by decide) (by decide)

def g27 : Edges 12 := [(1,0), (1,6), (2,0), (3,0), (4,0), (5,0), (7,6), (7,8), (7,9), (7,10), (7,11)]
def g28 : Edges 11 := [(0,5), (6,5), (6,7), (6,8), (6,9), (6,10)]
def g29 : Edges 7 := [(0,1), (2,1), (2,3), (2,4), (2,5), (2,6)]
def g30 : Edges 6 := [(0,1)]
theorem boundg30 : Universal (edge g30) 6 :=
  combine_pieces g30 g3 g17 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3]).get
    2 4 (by exact @boundg3) (by exact @boundg17) (by decide) (by decide)

def g29at2 : Rule (edge g29) :=
  labelled_rule g29 g7 g30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg7) (by exact @boundg30) (by decide) (by decide)

theorem boundg29 : Universal (edge g29) 12 :=
  single g29at2

theorem boundg28 : Universal (edge g28) 12 :=
  combine_pieces g28 g29 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg29) (by exact @boundg17) (by decide) (by decide)

def g27at0 : Rule (edge g27) :=
  labelled_rule g27 g28 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg28) (by exact @boundg7) (by decide) (by decide)

def g31 : Edges 11 := [(1,0), (1,6), (2,0), (3,0), (4,0), (5,0)]
def g32 : Edges 7 := [(1,0), (1,6), (2,0), (3,0), (4,0), (5,0)]
def g33 : Edges 6 := [(0,5)]
theorem boundg33 : Universal (edge g33) 6 :=
  combine_pieces g33 g3 g17 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]).get
    2 4 (by exact @boundg3) (by exact @boundg17) (by decide) (by decide)

def g32at0 : Rule (edge g32) :=
  labelled_rule g32 g33 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg33) (by exact @boundg7) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 12 :=
  single g32at0

theorem boundg31 : Universal (edge g31) 12 :=
  combine_pieces g31 g32 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg32) (by exact @boundg17) (by decide) (by decide)

def g27at7 : Rule (edge g27) :=
  labelled_rule g27 g7 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg31) (by decide) (by decide)

noncomputable def root06 : Rooting (edge g27) :=
  ⟨0,([0, 0, 0, 0, 0, 0, 1, 6, 7, 7, 7, 7]).get,
    ([0, 1, 1, 1, 1, 1, 2, 3, 4, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 6, with the original twelve labels. -/
theorem case06 : Universal (edge g27) 22 :=
  Deferred.twelve root06 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g27at0 g27at7 (by decide) (by decide) (by decide) (by decide)

def g34 : Edges 12 := [(0,1), (1,5), (2,0), (3,0), (4,0), (6,5), (7,5), (8,6), (8,9), (8,10), (8,11)]
def g35 : Edges 11 := [(0,1), (2,0), (3,0), (4,0), (7,5), (7,8), (7,9), (7,10)]
def g36 : Edges 5 := [(1,0), (1,2), (1,3), (1,4)]
def g36at1 : Rule (edge g36) :=
  labelled_rule g36 g7 g17 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg7) (by exact @boundg17) (by decide) (by decide)

theorem boundg36 : Universal (edge g36) 8 :=
  single g36at1

def g37 : Edges 6 := [(0,1), (2,0), (3,0), (4,0)]
def g38 : Edges 5 := [(0,1), (2,0), (3,0), (4,0)]
def g38at0 : Rule (edge g38) :=
  labelled_rule g38 g4 g8 ([.inr (.inr ()), .inr (.inl 0), .inl 0, .inl 1, .inl 2]).get
    3 1 (by exact @boundg4) (by exact @boundg8) (by decide) (by decide)

theorem boundg38 : Universal (edge g38) 7 :=
  single g38at0

theorem boundg37 : Universal (edge g37) 7 :=
  combine_pieces g37 g38 g8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg38) (by exact @boundg8) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 12 :=
  combine_pieces g35 g36 g37 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg36) (by exact @boundg37) (by decide) (by decide)

def g34at5 : Rule (edge g34) :=
  labelled_rule g34 g35 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg35) (by exact @boundg7) (by decide) (by decide)

def g39 : Edges 11 := [(0,1), (1,5), (2,0), (3,0), (4,0), (6,5), (7,5)]
def g40 : Edges 8 := [(0,1), (1,5), (2,0), (3,0), (4,0), (6,5), (7,5)]
def g41 : Edges 7 := [(0,1), (2,0), (3,0), (4,0)]
def g42 : Edges 2 := []
theorem boundg42 : Universal (edge g42) 2 :=
  linear g42 ([0, 1]).get (by decide) (by decide)

theorem boundg41 : Universal (edge g41) 7 :=
  combine_pieces g41 g38 g42 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg38) (by exact @boundg42) (by decide) (by decide)

def g40at5 : Rule (edge g40) :=
  labelled_rule g40 g41 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6]).get
    7 0 (by exact @boundg41) (by exact @boundg7) (by decide) (by decide)

theorem boundg40 : Universal (edge g40) 14 :=
  single g40at5

theorem boundg39 : Universal (edge g39) 14 :=
  combine_pieces g39 g40 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    14 3 (by exact @boundg40) (by exact @boundg4) (by decide) (by decide)

def g34at8 : Rule (edge g34) :=
  labelled_rule g34 g7 g39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg7) (by exact @boundg39) (by decide) (by decide)

noncomputable def root07 : Rooting (edge g34) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 8]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 7, with the original twelve labels. -/
theorem case07 : Universal (edge g34) 22 :=
  Deferred.twelve root07 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g34at5 g34at8 (by decide) (by decide) (by decide) (by decide)

def g43 : Edges 12 := [(1,0), (1,5), (2,0), (3,0), (4,0), (6,5), (7,5), (8,6), (8,9), (8,10), (8,11)]
def g44 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (7,5), (7,8), (7,9), (7,10)]
def g45 : Edges 6 := [(2,0), (2,3), (2,4), (2,5)]
theorem boundg45 : Universal (edge g45) 8 :=
  combine_pieces g45 g36 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg36) (by exact @boundg8) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 13 :=
  combine_pieces g44 g24 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg24) (by exact @boundg45) (by decide) (by decide)

def g43at5 : Rule (edge g43) :=
  labelled_rule g43 g44 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg44) (by exact @boundg7) (by decide) (by decide)

def g46 : Edges 11 := [(1,0), (2,0), (3,0), (5,4), (6,4), (7,5), (7,8), (7,9), (7,10)]
def g47 : Edges 7 := [(1,0), (2,0), (3,1), (3,4), (3,5), (3,6)]
def g48 : Edges 6 := [(1,0), (2,0)]
def g49 : Edges 3 := [(1,0), (2,0)]
def g49at0 : Rule (edge g49) :=
  labelled_rule g49 g42 g7 ([.inr (.inr ()), .inl 0, .inl 1]).get
    2 0 (by exact @boundg42) (by exact @boundg7) (by decide) (by decide)

theorem boundg49 : Universal (edge g49) 4 :=
  single g49at0

theorem boundg48 : Universal (edge g48) 6 :=
  combine_pieces g48 g49 g4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]).get
    4 3 (by exact @boundg49) (by exact @boundg4) (by decide) (by decide)

def g47at3 : Rule (edge g47) :=
  labelled_rule g47 g7 g48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg7) (by exact @boundg48) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 12 :=
  single g47at3

theorem boundg46 : Universal (edge g46) 13 :=
  combine_pieces g46 g47 g6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @boundg47) (by exact @boundg6) (by decide) (by decide)

def g43at1 : Rule (edge g43) :=
  labelled_rule g43 g7 g46 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg7) (by exact @boundg46) (by decide) (by decide)

noncomputable def root08 : Rooting (edge g43) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 8]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 8, with the original twelve labels. -/
theorem case08 : Universal (edge g43) 22 :=
  Deferred.twelve root08 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g43at5 g43at1 (by decide) (by decide) (by decide) (by decide)

def g50 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (7,5), (8,6), (9,6), (10,7), (11,7)]
def g51 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (7,5), (8,5), (9,6), (10,6)]
def g52 : Edges 6 := [(2,0), (3,0), (4,1), (5,1)]
theorem boundg52 : Universal (edge g52) 7 :=
  combine_pieces g52 g49 g49 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2]).get
    4 4 (by exact @boundg49) (by exact @boundg49) (by decide) (by decide)

theorem boundg51 : Universal (edge g51) 12 :=
  combine_pieces g51 g20 g52 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg20) (by exact @boundg52) (by decide) (by decide)

def g50at5 : Rule (edge g50) :=
  labelled_rule g50 g51 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg51) (by exact @boundg7) (by decide) (by decide)

def g53 : Edges 11 := [(0,4), (5,4), (6,4), (7,5), (8,5), (9,6), (10,6)]
def g54 : Edges 8 := [(0,1), (2,1), (3,1), (4,2), (5,2), (6,3), (7,3)]
def g55 : Edges 7 := [(3,1), (4,1), (5,2), (6,2)]
def g56 : Edges 4 := [(2,1), (3,1)]
theorem boundg56 : Universal (edge g56) 4 :=
  combine_pieces g56 g49 g8 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg49) (by exact @boundg8) (by decide) (by decide)

theorem boundg55 : Universal (edge g55) 7 :=
  combine_pieces g55 g49 g56 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3]).get
    4 4 (by exact @boundg49) (by exact @boundg56) (by decide) (by decide)

def g54at1 : Rule (edge g54) :=
  labelled_rule g54 g55 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg55) (by exact @boundg7) (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 14 :=
  single g54at1

theorem boundg53 : Universal (edge g53) 14 :=
  combine_pieces g53 g54 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg54) (by exact @boundg4) (by decide) (by decide)

def g50at0 : Rule (edge g50) :=
  labelled_rule g50 g7 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg7) (by exact @boundg53) (by decide) (by decide)

noncomputable def root09 : Rooting (edge g50) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 6, 7, 7]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 9, with the original twelve labels. -/
theorem case09 : Universal (edge g50) 22 :=
  Deferred.twelve root09 {2, 3, 4} true (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g50at5 g50at0 (by decide) (by decide) (by decide) (by decide)

def g57 : Edges 12 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (5,7), (6,8), (6,9), (7,10), (7,11)]
def g58 : Edges 11 := [(4,0), (4,5), (4,6), (5,7), (5,8), (6,9), (6,10)]
def g59 : Edges 8 := [(1,0), (1,2), (1,3), (2,4), (2,5), (3,6), (3,7)]
def g60 : Edges 7 := [(1,3), (1,4), (2,5), (2,6)]
def g61 : Edges 3 := [(0,1), (0,2)]
def g61at0 : Rule (edge g61) :=
  labelled_rule g61 g7 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg7) (by exact @boundg42) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 4 :=
  single g61at0

def g62 : Edges 4 := [(1,2), (1,3)]
theorem boundg62 : Universal (edge g62) 4 :=
  combine_pieces g62 g61 g8 ([.inr 0, .inl 0, .inl 1, .inl 2]).get
    4 1 (by exact @boundg61) (by exact @boundg8) (by decide) (by decide)

theorem boundg60 : Universal (edge g60) 7 :=
  combine_pieces g60 g61 g62 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inr 2, .inr 3]).get
    4 4 (by exact @boundg61) (by exact @boundg62) (by decide) (by decide)

def g59at1 : Rule (edge g59) :=
  labelled_rule g59 g7 g60 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg7) (by exact @boundg60) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 14 :=
  single g59at1

theorem boundg58 : Universal (edge g58) 14 :=
  combine_pieces g58 g59 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg59) (by exact @boundg4) (by decide) (by decide)

def g57at0 : Rule (edge g57) :=
  labelled_rule g57 g58 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg58) (by exact @boundg7) (by decide) (by decide)

def g63 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (5,7), (5,8), (6,9), (6,10)]
def g64 : Edges 6 := [(0,2), (0,3), (1,4), (1,5)]
theorem boundg64 : Universal (edge g64) 7 :=
  combine_pieces g64 g61 g61 ([.inl 0, .inr 0, .inl 1, .inl 2, .inr 1, .inr 2]).get
    4 4 (by exact @boundg61) (by exact @boundg61) (by decide) (by decide)

theorem boundg63 : Universal (edge g63) 12 :=
  combine_pieces g63 g24 g64 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg24) (by exact @boundg64) (by decide) (by decide)

def g57at5 : Rule (edge g57) :=
  labelled_rule g57 g7 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg63) (by decide) (by decide)

noncomputable def root10 : Rooting (edge g57) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 6, 7, 7]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 4, 4, 4]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 10, with the original twelve labels. -/
theorem case10 : Universal (edge g57) 22 :=
  Deferred.twelve root10 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g57at0 g57at5 (by decide) (by decide) (by decide) (by decide)

def g65 : Edges 12 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (5,7), (8,6), (8,9), (8,10), (8,11)]
def g66 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (7,8), (7,9), (7,10)]
def g67 : Edges 7 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6)]
def g68 : Edges 6 := [(4,0), (4,5)]
def g69 : Edges 3 := [(1,0), (1,2)]
def g69at0 : Rule (edge g69) :=
  labelled_rule g69 g3 g7 ([.inr (.inr ()), .inl 0, .inl 1]).get
    2 0 (by exact @boundg3) (by exact @boundg7) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 4 :=
  single g69at0

theorem boundg68 : Universal (edge g68) 6 :=
  combine_pieces g68 g69 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 3 (by exact @boundg69) (by exact @boundg4) (by decide) (by decide)

def g67at0 : Rule (edge g67) :=
  labelled_rule g67 g68 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg68) (by exact @boundg7) (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 12 :=
  single g67at0

theorem boundg66 : Universal (edge g66) 13 :=
  combine_pieces g66 g67 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 6 (by exact @boundg67) (by exact @boundg13) (by decide) (by decide)

def g65at6 : Rule (edge g65) :=
  labelled_rule g65 g66 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg66) (by exact @boundg7) (by decide) (by decide)

def g65at5 : Rule (edge g65) :=
  labelled_rule g65 g7 g44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg7) (by exact @boundg44) (by decide) (by decide)

noncomputable def root11 : Rooting (edge g65) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 8]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 11, with the original twelve labels. -/
theorem case11 : Universal (edge g65) 22 :=
  Deferred.twelve root11 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g65at6 g65at5 (by decide) (by decide) (by decide) (by decide)

def g70 : Edges 12 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (5,7), (6,8), (8,9), (8,10), (8,11)]
def g71 : Edges 11 := [(4,0), (4,5), (4,6), (5,7), (7,8), (7,9), (7,10)]
def g72 : Edges 8 := [(1,0), (1,2), (1,3), (2,4), (4,5), (4,6), (4,7)]
def g73 : Edges 7 := [(1,3), (3,4), (3,5), (3,6)]
def g74 : Edges 5 := [(0,1), (1,2), (1,3), (1,4)]
def g74at1 : Rule (edge g74) :=
  labelled_rule g74 g8 g4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)]).get
    1 3 (by exact @boundg8) (by exact @boundg4) (by decide) (by decide)

theorem boundg74 : Universal (edge g74) 7 :=
  single g74at1

theorem boundg73 : Universal (edge g73) 7 :=
  combine_pieces g73 g74 g42 ([.inr 0, .inl 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 2 (by exact @boundg74) (by exact @boundg42) (by decide) (by decide)

def g72at1 : Rule (edge g72) :=
  labelled_rule g72 g7 g73 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg7) (by exact @boundg73) (by decide) (by decide)

theorem boundg72 : Universal (edge g72) 14 :=
  single g72at1

theorem boundg71 : Universal (edge g71) 14 :=
  combine_pieces g71 g72 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg72) (by exact @boundg4) (by decide) (by decide)

def g70at0 : Rule (edge g70) :=
  labelled_rule g70 g71 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg71) (by exact @boundg7) (by decide) (by decide)

def g75 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (5,7), (7,8), (7,9), (7,10)]
def g76 : Edges 6 := [(0,2), (2,3), (2,4), (2,5)]
theorem boundg76 : Universal (edge g76) 7 :=
  combine_pieces g76 g74 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg74) (by exact @boundg8) (by decide) (by decide)

theorem boundg75 : Universal (edge g75) 12 :=
  combine_pieces g75 g24 g76 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 7 (by exact @boundg24) (by exact @boundg76) (by decide) (by decide)

def g70at5 : Rule (edge g70) :=
  labelled_rule g70 g7 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg75) (by decide) (by decide)

noncomputable def root12 : Rooting (edge g70) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 8]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 5]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 12, with the original twelve labels. -/
theorem case12 : Universal (edge g70) 22 :=
  Deferred.twelve root12 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g70at0 g70at5 (by decide) (by decide) (by decide) (by decide)

def g77 : Edges 12 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (6,8), (7,5), (9,8), (10,8), (11,9)]
def g78 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (5,7), (8,7), (9,7), (10,8)]
def g79 : Edges 6 := [(0,2), (3,2), (4,2), (5,3)]
def g80 : Edges 5 := [(0,1), (2,1), (3,1), (4,2)]
def g81 : Edges 4 := [(3,1)]
def g82 : Edges 3 := [(2,0)]
theorem boundg82 : Universal (edge g82) 3 :=
  combine_pieces g82 g11 g8 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg11) (by exact @boundg8) (by decide) (by decide)

theorem boundg81 : Universal (edge g81) 4 :=
  combine_pieces g81 g8 g82 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg8) (by exact @boundg82) (by decide) (by decide)

def g80at1 : Rule (edge g80) :=
  labelled_rule g80 g81 g7 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    4 0 (by exact @boundg81) (by exact @boundg7) (by decide) (by decide)

theorem boundg80 : Universal (edge g80) 8 :=
  single g80at1

theorem boundg79 : Universal (edge g79) 8 :=
  combine_pieces g79 g80 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg80) (by exact @boundg8) (by decide) (by decide)

theorem boundg78 : Universal (edge g78) 13 :=
  combine_pieces g78 g20 g79 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg20) (by exact @boundg79) (by decide) (by decide)

def g77at5 : Rule (edge g77) :=
  labelled_rule g77 g78 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg78) (by exact @boundg7) (by decide) (by decide)

def g83 : Edges 11 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5), (8,7), (9,7), (10,8)]
def g84 : Edges 7 := [(0,1), (0,2), (0,3), (0,4), (1,5), (6,5)]
def g85 : Edges 6 := [(0,4), (5,4)]
def g86 : Edges 3 := [(0,1), (2,1)]
def g86at0 : Rule (edge g86) :=
  labelled_rule g86 g7 g11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1)]).get
    0 2 (by exact @boundg7) (by exact @boundg11) (by decide) (by decide)

theorem boundg86 : Universal (edge g86) 4 :=
  single g86at0

theorem boundg85 : Universal (edge g85) 6 :=
  combine_pieces g85 g86 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2]).get
    4 3 (by exact @boundg86) (by exact @boundg4) (by decide) (by decide)

def g84at0 : Rule (edge g84) :=
  labelled_rule g84 g7 g85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg7) (by exact @boundg85) (by decide) (by decide)

theorem boundg84 : Universal (edge g84) 12 :=
  single g84at0

def g87 : Edges 4 := [(1,0), (2,0), (3,1)]
def g87at1 : Rule (edge g87) :=
  labelled_rule g87 g8 g11 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inl 0]).get
    1 2 (by exact @boundg8) (by exact @boundg11) (by decide) (by decide)

theorem boundg87 : Universal (edge g87) 5 :=
  single g87at1

theorem boundg83 : Universal (edge g83) 12 :=
  combine_pieces g83 g84 g87 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg84) (by exact @boundg87) (by decide) (by decide)

def g77at6 : Rule (edge g77) :=
  labelled_rule g77 g7 g83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @boundg7) (by exact @boundg83) (by decide) (by decide)

noncomputable def root13 : Rooting (edge g77) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 9]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 6]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 13, with the original twelve labels. -/
theorem case13 : Universal (edge g77) 22 :=
  Deferred.twelve root13 {2, 3, 4} true (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g77at5 g77at6 (by decide) (by decide) (by decide) (by decide)

def g88 : Edges 12 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (7,6), (8,7), (8,9), (8,10), (8,11)]
def g89 : Edges 11 := [(4,0), (4,5), (6,5), (7,6), (7,8), (7,9), (7,10)]
def g90 : Edges 8 := [(1,0), (1,2), (3,2), (4,3), (4,5), (4,6), (4,7)]
def g91 : Edges 7 := [(1,0), (1,2), (3,2)]
def g92 : Edges 4 := [(1,0), (1,2), (3,2)]
def g93 : Edges 3 := [(2,1)]
theorem boundg93 : Universal (edge g93) 3 :=
  combine_pieces g93 g8 g11 ([.inl 0, .inr 0, .inr 1]).get
    1 2 (by exact @boundg8) (by exact @boundg11) (by decide) (by decide)

def g92at1 : Rule (edge g92) :=
  labelled_rule g92 g7 g93 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2)]).get
    0 3 (by exact @boundg7) (by exact @boundg93) (by decide) (by decide)

theorem boundg92 : Universal (edge g92) 6 :=
  single g92at1

theorem boundg91 : Universal (edge g91) 7 :=
  combine_pieces g91 g92 g4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2]).get
    6 3 (by exact @boundg92) (by exact @boundg4) (by decide) (by decide)

def g90at4 : Rule (edge g90) :=
  labelled_rule g90 g7 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg7) (by exact @boundg91) (by decide) (by decide)

theorem boundg90 : Universal (edge g90) 14 :=
  single g90at4

theorem boundg89 : Universal (edge g89) 14 :=
  combine_pieces g89 g90 g4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @boundg90) (by exact @boundg4) (by decide) (by decide)

def g88at0 : Rule (edge g88) :=
  labelled_rule g88 g89 g7 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg89) (by exact @boundg7) (by decide) (by decide)

def g94 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (6,5), (7,6), (7,8), (7,9), (7,10)]
def g95 : Edges 6 := [(1,0), (2,1), (2,3), (2,4), (2,5)]
def g96 : Edges 5 := [(1,0)]
theorem boundg96 : Universal (edge g96) 5 :=
  combine_pieces g96 g11 g4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]).get
    2 3 (by exact @boundg11) (by exact @boundg4) (by decide) (by decide)

def g95at2 : Rule (edge g95) :=
  labelled_rule g95 g7 g96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg7) (by exact @boundg96) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 10 :=
  single g95at2

theorem boundg94 : Universal (edge g94) 14 :=
  combine_pieces g94 g95 g24 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @boundg95) (by exact @boundg24) (by decide) (by decide)

def g88at5 : Rule (edge g88) :=
  labelled_rule g88 g7 g94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @boundg7) (by exact @boundg94) (by decide) (by decide)

noncomputable def root14 : Rooting (edge g88) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 6, 7, 8, 8, 8]).get,
    ([0, 1, 1, 1, 1, 2, 3, 4, 5, 6, 6, 6]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 14, with the original twelve labels. -/
theorem case14 : Universal (edge g88) 22 :=
  Deferred.twelve root14 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g88at0 g88at5 (by decide) (by decide) (by decide) (by decide)

def g97 : Edges 12 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (5,7), (8,6), (8,9), (8,10), (9,11)]
def g98 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (5,1), (5,6), (7,8), (7,9), (8,10)]
def g99 : Edges 4 := [(0,1), (0,2), (1,3)]
def g99at1 : Rule (edge g99) :=
  labelled_rule g99 g3 g8 ([.inl 0, .inr (.inr ()), .inl 1, .inr (.inl 0)]).get
    2 1 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 5 :=
  single g99at1

theorem boundg98 : Universal (edge g98) 12 :=
  combine_pieces g98 g67 g99 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 5 (by exact @boundg67) (by exact @boundg99) (by decide) (by decide)

def g97at6 : Rule (edge g97) :=
  labelled_rule g97 g98 g7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg98) (by exact @boundg7) (by decide) (by decide)

def g100 : Edges 11 := [(1,0), (2,0), (3,0), (4,0), (7,5), (7,8), (7,9), (8,10)]
def g101 : Edges 6 := [(2,0), (2,3), (2,4), (3,5)]
def g102 : Edges 5 := [(1,0), (1,2), (1,3), (2,4)]
def g103 : Edges 4 := [(1,3)]
def g104 : Edges 3 := [(0,2)]
theorem boundg104 : Universal (edge g104) 3 :=
  combine_pieces g104 g3 g8 ([.inl 0, .inr 0, .inl 1]).get
    2 1 (by exact @boundg3) (by exact @boundg8) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 4 :=
  combine_pieces g103 g8 g104 ([.inl 0, .inr 0, .inr 1, .inr 2]).get
    1 3 (by exact @boundg8) (by exact @boundg104) (by decide) (by decide)

def g102at1 : Rule (edge g102) :=
  labelled_rule g102 g7 g103 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    0 4 (by exact @boundg7) (by exact @boundg103) (by decide) (by decide)

theorem boundg102 : Universal (edge g102) 8 :=
  single g102at1

theorem boundg101 : Universal (edge g101) 8 :=
  combine_pieces g101 g102 g8 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 1 (by exact @boundg102) (by exact @boundg8) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 13 :=
  combine_pieces g100 g24 g101 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg24) (by exact @boundg101) (by decide) (by decide)

def g97at5 : Rule (edge g97) :=
  labelled_rule g97 g7 g100 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @boundg7) (by exact @boundg100) (by decide) (by decide)

noncomputable def root15 : Rooting (edge g97) :=
  ⟨0,([0, 0, 0, 0, 0, 1, 5, 5, 6, 8, 8, 9]).get,
    ([0, 1, 1, 1, 1, 2, 3, 3, 4, 5, 5, 6]).get,rfl,by decide,by decide,by decide⟩

/-- Round-38 residual 15, with the original twelve labels. -/
theorem case15 : Universal (edge g97) 22 :=
  Deferred.twelve root15 {2, 3, 4} false (by decide) (by decide)
    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) g97at6 g97at5 (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.DeferredCases

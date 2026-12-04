import Sumner_LeafGap
import Sumner_ShortGapsLayer01x01
import Sumner_ShortGapsLayer01x02
import Sumner_ShortGapsLayer01x03
import Sumner_ShortGapsLayer01x04
import Sumner_ShortGapsLayer02x01

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortGaps
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem middle0 : PortOrder.Middle (edge g4) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g4) middle0grade 13 6 6 {3}
    [(2,3,false,0), (4,3,false,0), (6,3,false,0), (0,2,true,0), (5,4,true,0), (1,0,false,0), (7,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g4) (edge g6) middle0grade {3} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg7 : Universal (edge g7) 7 :=
  combine_pieces g7 g8 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2]).get
    3 4 (by exact @boundg8) (by exact @boundg9) (by decide) (by decide)

theorem boundg10 : Universal (edge g10) 7 :=
  combine_pieces g10 g11 g12 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3]).get
    4 3 (by exact @boundg11) (by exact @boundg12) (by decide) (by decide)

def g15p2 : Rule (edge g15) :=
  labelled_rule g15 g6 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg6) (by exact @boundg16) (by decide) (by decide)

def g17p1 : Rule (edge g17) :=
  labelled_rule g17 g6 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0]).get
    1 5 (by exact @boundg6) (by exact @boundg18) (by decide) (by decide)

def g17p3 : Rule (edge g17) :=
  labelled_rule g17 g1 g19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg19) (by decide) (by decide)

def g22p2 : Rule (edge g22) :=
  labelled_rule g22 g23 g16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg23) (by exact @boundg16) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g23 g18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg23) (by exact @boundg18) (by decide) (by decide)

def g24p3 : Rule (edge g24) :=
  labelled_rule g24 g1 g25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg25) (by decide) (by decide)

theorem middle1 : PortOrder.Middle (edge g28) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g28) middle1grade 13 6 6 {2}
    [(0,2,false,0), (3,2,false,0), (6,2,false,0), (1,0,true,0), (4,3,true,0), (5,3,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g28) (edge g6) middle1grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g28p2 : Rule (edge g28) :=
  labelled_rule g28 g30 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg30) (by exact @boundg1) (by decide) (by decide)

def g28p3 : Rule (edge g28) :=
  labelled_rule g28 g1 g31 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg31) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g36 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    6 1 (by exact @boundg36) (by exact @boundg6) (by decide) (by decide)

def g35p1 : Rule (edge g35) :=
  labelled_rule g35 g37 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 0 (by exact @boundg37) (by exact @boundg1) (by decide) (by decide)

theorem middle2 : PortOrder.Middle (edge g42) 15 7 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g42) middle2grade 15 7 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g42) (edge g6) middle2grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg44 : Universal (edge g44) 8 :=
  combine_pieces g44 g45 g46 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3]).get
    6 4 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

def g42p3 : Rule (edge g42) :=
  labelled_rule g42 g1 g47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg47) (by decide) (by decide)

theorem middle3 : PortOrder.Middle (edge g52) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g52) middle3grade 14 6 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (6,3,true,0), (8,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g52) (edge g6) middle3grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g52p3 : Rule (edge g52) :=
  labelled_rule g52 g1 g54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg54) (by decide) (by decide)

def g57p3 : Rule (edge g57) :=
  labelled_rule g57 g6 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg58) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 10 :=
  combine_pieces g59 g60 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg60) (by exact @boundg6) (by decide) (by decide)

def g63p3 : Rule (edge g63) :=
  labelled_rule g63 g23 g58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg58) (by decide) (by decide)

def g65p1 : Rule (edge g65) :=
  labelled_rule g65 g23 g66 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg23) (by exact @boundg66) (by decide) (by decide)

def g65p6 : Rule (edge g65) :=
  labelled_rule g65 g1 g60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg60) (by decide) (by decide)

theorem middle4 : PortOrder.Middle (edge g72) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g72) middle4grade 16 7 8 {0}
    [(1,0,false,0), (2,1,true,0), (3,2,false,0), (7,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,0,true,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g72) (edge g6) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg73 : Universal (edge g73) 9 :=
  combine_pieces g73 g45 g74 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg45) (by exact @boundg74) (by decide) (by decide)

def g72p3 : Rule (edge g72) :=
  labelled_rule g72 g1 g75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg75) (by decide) (by decide)

theorem middle5 : PortOrder.Middle (edge g87) 27 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g87) middle5grade 27 11 13 {1}
    [(0,1,false,0), (2,1,false,0), (4,0,true,0), (9,0,true,0), (3,2,true,0), (5,4,false,0), (10,9,false,0), (6,5,true,0), (8,5,true,0), (11,10,true,0), (13,10,true,0), (7,6,false,0), (12,11,false,0), (14,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g87) (edge g6) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g86p0 : Rule (edge g86) :=
  labelled_rule g86 g88 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @boundg88) (by exact @boundg1) (by decide) (by decide)

theorem middle6 : PortOrder.Middle (edge g93) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g93) middle6grade 16 7 8 {6}
    [(5,6,true,0), (4,5,false,0), (8,5,false,0), (0,4,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (7,6,true,0), (9,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g93) (edge g6) middle6grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g93p0 : Rule (edge g93) :=
  labelled_rule g93 g90 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg90) (by exact @boundg1) (by decide) (by decide)

theorem boundg94 : Universal (edge g94) 9 :=
  combine_pieces g94 g95 g9 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4]).get
    5 4 (by exact @boundg95) (by exact @boundg9) (by decide) (by decide)

noncomputable def a14 : PortOrder.Rule (edge g84) :=
  PortOrder.labelled g84 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 13 0) (PortOrder.four 1 15 14 0)
    (PortOrder.forests g6 g9 g96 g1) (PortOrder.four_bounds g6 g9 g96 g1 (by exact @boundg6) (by exact @boundg9) (by exact @boundg96) (by exact @boundg1))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g9 g96 g1) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 10 :=
  combine_pieces g100 g89 g101 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4]).get
    8 5 (by exact @boundg89) (by exact @boundg101) (by decide) (by decide)

noncomputable def a16 : PortOrder.Rule (edge g99) :=
  PortOrder.labelled g99 (PortOrder.four 2 2 10 0) (PortOrder.four 2 2 13 0) (PortOrder.four 14 12 13 0)
    (PortOrder.forests g23 g102 g96 g1) (PortOrder.four_bounds g23 g102 g96 g1 (by exact @boundg23) (by exact @boundg102) (by exact @boundg96) (by exact @boundg1))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g99.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g102 g96 g1) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a17 : PortOrder.Rule (edge g97) :=
  PortOrder.labelled g97 (PortOrder.four 2 4 10 0) (PortOrder.four 2 4 13 0) (PortOrder.four 2 16 15 0)
    (PortOrder.forests g23 g9 g96 g1) (PortOrder.four_bounds g23 g9 g96 g1 (by exact @boundg23) (by exact @boundg9) (by exact @boundg96) (by exact @boundg1))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g97.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g9 g96 g1) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle7 : PortOrder.Middle (edge g103) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g103) middle7grade 32 14 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (12,0,false,0), (9,8,true,0), (13,12,true,0), (10,9,false,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (5,3,true,0), (16,1,false,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g103) (edge g6) middle7grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle8 : PortOrder.Middle (edge g105) 13 6 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g105) middle8grade 13 6 6 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,1,false,0), (7,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g105) (edge g6) middle8grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g107 g1 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg107) (by exact @boundg1) (by decide) (by decide)

def g105p2 : Rule (edge g105) :=
  labelled_rule g105 g1 g108 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @boundg1) (by exact @boundg108) (by decide) (by decide)

def g103p1 : Rule (edge g103) :=
  labelled_rule g103 g6 g109 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inl 0]).get
    1 19 (by exact @boundg6) (by exact @boundg109) (by decide) (by decide)

theorem middle9 : PortOrder.Middle (edge g114) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g114) middle9grade 14 6 7 {5}
    [(4,5,true,0), (6,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (7,5,true,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g114) (edge g6) middle9grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g113p0 : Rule (edge g113) :=
  labelled_rule g113 g115 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg115) (by exact @boundg1) (by decide) (by decide)

theorem boundg116 : Universal (edge g116) 8 :=
  combine_pieces g116 g29 g95 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inr 4]).get
    4 5 (by exact @boundg29) (by exact @boundg95) (by decide) (by decide)

noncomputable def a18 : PortOrder.Rule (edge g111) :=
  PortOrder.labelled g111 (PortOrder.four 1 2 8 0) (PortOrder.four 1 2 10 0) (PortOrder.four 9 11 10 0)
    (PortOrder.forests g6 g102 g106 g1) (PortOrder.four_bounds g6 g102 g106 g1 (by exact @boundg6) (by exact @boundg102) (by exact @boundg106) (by exact @boundg1))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g111.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g102 g106 g1) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a19 : PortOrder.Rule (edge g111) :=
  PortOrder.labelled g111 (PortOrder.four 1 2 8 0) (PortOrder.four 1 2 10 0) (PortOrder.four 11 10 10 0)
    (PortOrder.forests g6 g102 g106 g1) (PortOrder.four_bounds g6 g102 g106 g1 (by exact @boundg6) (by exact @boundg102) (by exact @boundg106) (by exact @boundg1))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g111.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g102 g106 g1) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(true,false), (false,true), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle10 : PortOrder.Middle (edge g117) 32 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g117) middle10grade 32 14 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (12,0,false,0), (9,8,true,0), (13,12,true,0), (10,9,false,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (5,3,true,0), (6,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g117) (edge g6) middle10grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g119p2 : Rule (edge g119) :=
  labelled_rule g119 g6 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg6) (by exact @boundg120) (by decide) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g1 g60 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 10 (by exact @boundg1) (by exact @boundg60) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 19 :=
  combine_pieces g121 g122 g60 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 6]).get
    16 10 (by exact @boundg122) (by exact @boundg60) (by decide) (by decide)

theorem middle11 : PortOrder.Middle (edge g123) 34 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge g123) middle11grade 34 15 20 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,0,false,0), (12,0,false,0), (9,8,true,0), (13,12,true,0), (10,9,false,0), (11,9,false,0), (14,13,false,0), (15,13,false,0), (5,3,true,0), (6,3,true,0), (16,3,false,0), (17,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g123) (edge g6) middle11grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g125p2 : Rule (edge g125) :=
  labelled_rule g125 g23 g120 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg23) (by exact @boundg120) (by decide) (by decide)

theorem boundg129 : Universal (edge g129) 14 :=
  combine_pieces g129 g130 g131 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 8 (by exact @boundg130) (by exact @boundg131) (by decide) (by decide)

def g136p2 : Rule (edge g136) :=
  labelled_rule g136 g1 g137 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg1) (by exact @boundg137) (by decide) (by decide)

noncomputable def a21 : PortOrder.Rule (edge g136) :=
  PortOrder.labelled g136 (PortOrder.four 2 0 3 0) (PortOrder.four 2 0 4 0) (PortOrder.four 5 0 4 0)
    (PortOrder.forests g23 g1 g5 g1) (PortOrder.four_bounds g23 g1 g5 g1 (by exact @boundg23) (by exact @boundg1) (by exact @boundg5) (by exact @boundg1))
    a21roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g136.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g1 g5 g1) p)) (a21roles e.1) (a21roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g140p6 : Rule (edge g140) :=
  labelled_rule g140 g6 g141 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg6) (by exact @boundg141) (by decide) (by decide)

noncomputable def a23 : PortOrder.Rule (edge g138) :=
  PortOrder.labelled g138 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 13 0) (PortOrder.four 1 15 14 0)
    (PortOrder.forests g6 g128 g145 g1) (PortOrder.four_bounds g6 g128 g145 g1 (by exact @boundg6) (by exact @boundg128) (by exact @boundg145) (by exact @boundg1))
    a23roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g138.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g128 g145 g1) p)) (a23roles e.1) (a23roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg147 : Universal (edge g147) 13 :=
  combine_pieces g147 g130 g148 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 7 (by exact @boundg130) (by exact @boundg148) (by decide) (by decide)

def g153p6 : Rule (edge g153) :=
  labelled_rule g153 g6 g154 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg6) (by exact @boundg154) (by decide) (by decide)

theorem middle13 : PortOrder.Middle (edge g158) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g158) middle13grade 13 5 6 {3}
    [(0,3,true,0), (4,3,true,0), (7,3,true,0), (1,0,false,0), (5,4,false,0), (6,4,false,0), (2,1,false,0), (8,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g158) (edge g6) middle13grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg159 : Universal (edge g159) 8 :=
  combine_pieces g159 g160 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg160) (by exact @boundg102) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 7 :=
  LeafCertificates.relabel g161 g30 ([0, 1, 6, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg30) (by decide)

noncomputable def a26 : PortOrder.Rule (edge g151) :=
  PortOrder.labelled g151 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 12 0) (PortOrder.four 1 15 13 0)
    (PortOrder.forests g6 g128 g162 g1) (PortOrder.four_bounds g6 g128 g162 g1 (by exact @boundg6) (by exact @boundg128) (by exact @boundg162) (by exact @boundg1))
    a26roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g151.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g128 g162 g1) p)) (a26roles e.1) (a26roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 8 :=
  LeafCertificates.relabel g165 g160 ([4, 0, 1, 2, 3, 5]).get true (by decide) (by decide) (by exact @boundg160) (by decide)

theorem boundg168 : Universal (edge g168) 13 :=
  combine_pieces g168 g169 g166 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    9 6 (by exact @boundg169) (by exact @boundg166) (by decide) (by decide)

theorem middle14 : PortOrder.Middle (edge g172) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g172) middle14grade 22 9 11 {4}
    [(3,4,true,0), (2,3,false,0), (6,3,false,0), (0,2,true,0), (1,0,false,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,9,true,0), (11,8,false,0), (5,4,true,0), (12,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g172) (edge g6) middle14grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg175 : Universal (edge g175) 8 :=
  combine_pieces g175 g176 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 1 (by exact @boundg176) (by exact @boundg6) (by decide) (by decide)

noncomputable def a29 : PortOrder.Rule (edge g170) :=
  PortOrder.labelled g170 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 13 0) (PortOrder.four 1 15 14 0)
    (PortOrder.forests g6 g9 g177 g1) (PortOrder.four_bounds g6 g9 g177 g1 (by exact @boundg6) (by exact @boundg9) (by exact @boundg177) (by exact @boundg1))
    a29roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g170.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g9 g177 g1) p)) (a29roles e.1) (a29roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle15 : PortOrder.Middle (edge g180) 23 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g180) middle15grade 23 10 11 {2}
    [(0,2,true,0), (3,2,true,0), (1,0,false,0), (7,0,false,0), (4,3,false,0), (6,3,false,0), (8,7,true,0), (5,4,true,0), (9,8,false,0), (10,9,true,0), (11,8,false,0), (12,2,false,0), (13,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g180) (edge g6) middle15grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g183p0 : Rule (edge g183) :=
  labelled_rule g183 g23 g9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg23) (by exact @boundg9) (by decide) (by decide)

theorem boundg184 : Universal (edge g184) 6 :=
  combine_pieces g184 g101 g6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4]).get
    5 1 (by exact @boundg101) (by exact @boundg6) (by decide) (by decide)

theorem boundg186 : Universal (edge g186) 12 :=
  combine_pieces g186 g187 g9 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @boundg187) (by exact @boundg9) (by decide) (by decide)

noncomputable def a30 : PortOrder.Rule (edge g178) :=
  PortOrder.labelled g178 (PortOrder.four 2 4 10 0) (PortOrder.four 2 4 13 0) (PortOrder.four 2 16 15 0)
    (PortOrder.forests g23 g9 g177 g1) (PortOrder.four_bounds g23 g9 g177 g1 (by exact @boundg23) (by exact @boundg9) (by exact @boundg177) (by exact @boundg1))
    a30roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g178.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g9 g177 g1) p)) (a30roles e.1) (a30roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg189 : Universal (edge g189) 16 :=
  combine_pieces g189 g190 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg190) (by exact @boundg191) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 14 :=
  combine_pieces g197 g198 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg198) (by exact @boundg199) (by decide) (by decide)

noncomputable def a31 : PortOrder.Rule (edge g195) :=
  PortOrder.labelled g195 (PortOrder.four 0 11 3 2) (PortOrder.four 0 16 3 2) (PortOrder.four 0 16 16 13)
    (PortOrder.forests g1 g190 g12 g23) (PortOrder.four_bounds g1 g190 g12 g23 (by exact @boundg1) (by exact @boundg190) (by exact @boundg12) (by exact @boundg23))
    a31roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g195.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g190 g12 g23) p)) (a31roles e.1) (a31roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

def g203p0 : Rule (edge g203) :=
  labelled_rule g203 g6 g193 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0]).get
    1 4 (by exact @boundg6) (by exact @boundg193) (by decide) (by decide)

def g203p3 : Rule (edge g203) :=
  labelled_rule g203 g1 g204 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4)]).get
    0 7 (by exact @boundg1) (by exact @boundg204) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 13 :=
  combine_pieces g206 g131 g207 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 8 (by exact @boundg131) (by exact @boundg207) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 9 :=
  LeafCertificates.relabel g213 g169 ([0, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg169) (by decide)

theorem boundg215 : Universal (edge g215) 16 :=
  combine_pieces g215 g190 g216 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg190) (by exact @boundg216) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 14 :=
  combine_pieces g219 g220 g199 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    10 7 (by exact @boundg220) (by exact @boundg199) (by decide) (by decide)

noncomputable def a36 : PortOrder.Rule (edge g217) :=
  PortOrder.labelled g217 (PortOrder.four 0 11 3 2) (PortOrder.four 0 16 3 2) (PortOrder.four 0 16 16 13)
    (PortOrder.forests g1 g190 g221 g23) (PortOrder.four_bounds g1 g190 g221 g23 (by exact @boundg1) (by exact @boundg190) (by exact @boundg221) (by exact @boundg23))
    a36roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g217.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g190 g221 g23) p)) (a36roles e.1) (a36roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem middle16 : PortOrder.Middle (edge g224) 24 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g224) middle16grade 24 11 12 {0}
    [(1,0,false,0), (3,0,false,0), (8,0,false,0), (4,3,true,0), (9,8,true,0), (5,4,false,0), (7,4,false,0), (10,9,false,0), (12,9,false,0), (6,5,true,0), (11,10,true,0), (2,1,false,0), (13,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g224) (edge g6) middle16grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg226 : Universal (edge g226) 8 :=
  combine_pieces g226 g176 g102 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @boundg176) (by exact @boundg102) (by decide) (by decide)

theorem middle17 : PortOrder.Middle (edge g228) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g228) middle17grade 13 5 6 {3}
    [(0,3,true,0), (4,3,true,0), (1,0,false,0), (5,4,false,0), (6,5,true,0), (7,4,false,0), (2,1,false,0), (8,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g228) (edge g6) middle17grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def a37 : PortOrder.Rule (edge g222) :=
  PortOrder.labelled g222 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 12 0) (PortOrder.four 1 15 13 0)
    (PortOrder.forests g6 g9 g230 g1) (PortOrder.four_bounds g6 g9 g230 g1 (by exact @boundg6) (by exact @boundg9) (by exact @boundg230) (by exact @boundg1))
    a37roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g222.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g9 g230 g1) p)) (a37roles e.1) (a37roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle18 : PortOrder.Middle (edge g234) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g234) middle18grade 24 11 13 {3}
    [(0,3,false,0), (4,3,false,0), (1,0,true,0), (8,0,true,0), (5,4,true,0), (7,4,true,0), (9,8,false,0), (6,5,false,0), (10,9,true,0), (11,10,false,0), (12,9,true,0), (2,1,true,0), (13,3,true,0), (14,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g234) (edge g6) middle18grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def a38 : PortOrder.Rule (edge g231) :=
  PortOrder.labelled g231 (PortOrder.four 2 4 10 0) (PortOrder.four 2 4 12 0) (PortOrder.four 2 16 14 0)
    (PortOrder.forests g23 g9 g230 g1) (PortOrder.four_bounds g23 g9 g230 g1 (by exact @boundg23) (by exact @boundg9) (by exact @boundg230) (by exact @boundg1))
    a38roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g231.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g9 g230 g1) p)) (a38roles e.1) (a38roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 16 :=
  combine_pieces g242 g243 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg243) (by exact @boundg191) (by decide) (by decide)

theorem boundg246 : Universal (edge g246) 19 :=
  combine_pieces g246 g198 g247 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    10 12 (by exact @boundg198) (by exact @boundg247) (by decide) (by decide)

noncomputable def a39 : PortOrder.Rule (edge g245) :=
  PortOrder.labelled g245 (PortOrder.four 0 11 3 2) (PortOrder.four 0 16 3 2) (PortOrder.four 0 16 16 13)
    (PortOrder.forests g1 g243 g12 g23) (PortOrder.four_bounds g1 g243 g12 g23 (by exact @boundg1) (by exact @boundg243) (by exact @boundg12) (by exact @boundg23))
    a39roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g245.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g243 g12 g23) p)) (a39roles e.1) (a39roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 13 :=
  combine_pieces g251 g148 g207 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    7 8 (by exact @boundg148) (by exact @boundg207) (by decide) (by decide)

theorem boundg253 : Universal (edge g253) 16 :=
  combine_pieces g253 g243 g216 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg243) (by exact @boundg216) (by decide) (by decide)

theorem boundg255 : Universal (edge g255) 19 :=
  combine_pieces g255 g220 g247 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    10 12 (by exact @boundg220) (by exact @boundg247) (by decide) (by decide)

noncomputable def a42 : PortOrder.Rule (edge g254) :=
  PortOrder.labelled g254 (PortOrder.four 0 11 3 2) (PortOrder.four 0 16 3 2) (PortOrder.four 0 16 16 13)
    (PortOrder.forests g1 g243 g221 g23) (PortOrder.four_bounds g1 g243 g221 g23 (by exact @boundg1) (by exact @boundg243) (by exact @boundg221) (by exact @boundg23))
    a42roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g254.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g243 g221 g23) p)) (a42roles e.1) (a42roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a43 : PortOrder.Rule (edge g256) :=
  PortOrder.labelled g256 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 11 0) (PortOrder.four 0 15 11 0)
    (PortOrder.forests g1 g191 g257 g1) (PortOrder.four_bounds g1 g191 g257 g1 (by exact @boundg1) (by exact @boundg191) (by exact @boundg257) (by exact @boundg1))
    a43roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g256.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g191 g257 g1) p)) (a43roles e.1) (a43roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 16 :=
  combine_pieces g259 g260 g191 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg260) (by exact @boundg191) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 12 :=
  combine_pieces g262 g263 g166 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg263) (by exact @boundg166) (by decide) (by decide)

theorem boundg265 : Universal (edge g265) 16 :=
  combine_pieces g265 g260 g216 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 4]).get
    16 5 (by exact @boundg260) (by exact @boundg216) (by decide) (by decide)

def g272p1 : Rule (edge g272) :=
  labelled_rule g272 g6 g273 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg6) (by exact @boundg273) (by decide) (by decide)

theorem middle19 : PortOrder.Middle (edge g277) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g277) middle19grade 16 7 8 {4}
    [(0,4,true,0), (5,4,true,0), (1,0,false,0), (6,5,false,0), (7,5,false,0), (2,1,true,0), (3,2,false,0), (8,4,true,0), (9,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g277) (edge g6) middle19grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g277p0 : Rule (edge g277) :=
  labelled_rule g277 g278 g1 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg278) (by exact @boundg1) (by decide) (by decide)

theorem boundg279 : Universal (edge g279) 9 :=
  combine_pieces g279 g29 g280 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inr 4, .inr 5]).get
    4 6 (by exact @boundg29) (by exact @boundg280) (by decide) (by decide)

noncomputable def a47 : PortOrder.Rule (edge g270) :=
  PortOrder.labelled g270 (PortOrder.four 1 4 10 0) (PortOrder.four 1 4 13 0) (PortOrder.four 1 15 14 0)
    (PortOrder.forests g6 g9 g281 g1) (PortOrder.four_bounds g6 g9 g281 g1 (by exact @boundg6) (by exact @boundg9) (by exact @boundg281) (by exact @boundg1))
    a47roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g270.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g9 g281 g1) p)) (a47roles e.1) (a47roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g23 g273 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 10 (by exact @boundg23) (by exact @boundg273) (by decide) (by decide)

theorem middle20 : PortOrder.Middle (edge g286) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g286) middle20grade 18 8 9 {1}
    [(0,1,true,0), (2,1,true,0), (4,0,false,0), (3,2,false,0), (5,4,true,0), (8,4,true,0), (6,5,false,0), (7,5,false,0), (9,1,false,0), (10,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g286) (edge g6) middle20grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg288 : Universal (edge g288) 10 :=
  combine_pieces g288 g289 g128 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    7 4 (by exact @boundg289) (by exact @boundg128) (by decide) (by decide)

noncomputable def a48 : PortOrder.Rule (edge g282) :=
  PortOrder.labelled g282 (PortOrder.four 2 4 10 0) (PortOrder.four 2 4 13 0) (PortOrder.four 2 16 15 0)
    (PortOrder.forests g23 g9 g281 g1) (PortOrder.four_bounds g23 g9 g281 g1 (by exact @boundg23) (by exact @boundg9) (by exact @boundg281) (by exact @boundg1))
    a48roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g282.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g9 g281 g1) p)) (a48roles e.1) (a48roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg291 : Universal (edge g291) 13 :=
  combine_pieces g291 g292 g160 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @boundg292) (by exact @boundg160) (by decide) (by decide)

theorem boundg294 : Universal (edge g294) 14 :=
  combine_pieces g294 g130 g295 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 8 (by exact @boundg130) (by exact @boundg295) (by decide) (by decide)

theorem boundg297 : Universal (edge g297) 14 :=
  combine_pieces g297 g298 g130 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5]).get
    8 9 (by exact @boundg298) (by exact @boundg130) (by decide) (by decide)

def g301p0 : Rule (edge g301) :=
  labelled_rule g301 g302 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg302) (by exact @boundg6) (by decide) (by decide)

def g304p0 : Rule (edge g304) :=
  labelled_rule g304 g306 g6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg306) (by exact @boundg6) (by decide) (by decide)

def g304p3 : Rule (edge g304) :=
  labelled_rule g304 g307 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg307) (by exact @boundg1) (by decide) (by decide)

noncomputable def a52 : PortOrder.Rule (edge g299) :=
  PortOrder.labelled g299 (PortOrder.four 0 10 4 1) (PortOrder.four 0 13 4 1) (PortOrder.four 0 13 15 11)
    (PortOrder.forests g1 g308 g309 g6) (PortOrder.four_bounds g1 g308 g309 g6 (by exact @boundg1) (by exact @boundg308) (by exact @boundg309) (by exact @boundg6))
    a52roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g299.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g308 g309 g6) p)) (a52roles e.1) (a52roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

def g312p0 : Rule (edge g312) :=
  labelled_rule g312 g302 g23 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0), .inr (.inl 1)]).get
    10 2 (by exact @boundg302) (by exact @boundg23) (by decide) (by decide)

def g314p0 : Rule (edge g314) :=
  labelled_rule g314 g306 g23 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1)]).get
    5 2 (by exact @boundg306) (by exact @boundg23) (by decide) (by decide)

def g314p3 : Rule (edge g314) :=
  labelled_rule g314 g315 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg315) (by exact @boundg1) (by decide) (by decide)

noncomputable def a53 : PortOrder.Rule (edge g310) :=
  PortOrder.labelled g310 (PortOrder.four 0 10 4 2) (PortOrder.four 0 13 4 2) (PortOrder.four 0 13 16 12)
    (PortOrder.forests g1 g308 g309 g23) (PortOrder.four_bounds g1 g308 g309 g23 (by exact @boundg1) (by exact @boundg308) (by exact @boundg309) (by exact @boundg23))
    a53roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g310.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g308 g309 g23) p)) (a53roles e.1) (a53roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem middle21 : PortOrder.Middle (edge g329) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g329) middle21grade 32 15 17 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (15,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g329) (edge g6) middle21grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 10 :=
  combine_pieces g332 g333 g334 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    10 4 (by exact @boundg333) (by exact @boundg334) (by decide) (by decide)

def g336p1 : Rule (edge g336) :=
  labelled_rule g336 g6 g338 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg6) (by exact @boundg338) (by decide) (by decide)

def g339p1 : Rule (edge g339) :=
  labelled_rule g339 g6 g340 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg340) (by decide) (by decide)

def g342p1 : Rule (edge g342) :=
  labelled_rule g342 g6 g343 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0]).get
    1 6 (by exact @boundg6) (by exact @boundg343) (by decide) (by decide)

def g342p4 : Rule (edge g342) :=
  labelled_rule g342 g317 g95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @boundg317) (by exact @boundg95) (by decide) (by decide)

theorem boundg344 : Universal (edge g344) 8 :=
  combine_pieces g344 g345 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5]).get
    8 1 (by exact @boundg345) (by exact @boundg6) (by decide) (by decide)

theorem middle22 : PortOrder.Middle (edge g348) 34 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g348) middle22grade 34 16 18 {2}
    [(1,2,true,0), (3,2,true,0), (16,2,false,0), (0,1,false,0), (7,1,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,0,true,0), (15,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g348) (edge g6) middle22grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg350 : Universal (edge g350) 11 :=
  combine_pieces g350 g351 g334 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6]).get
    10 4 (by exact @boundg351) (by exact @boundg334) (by decide) (by decide)

def g353p1 : Rule (edge g353) :=
  labelled_rule g353 g23 g338 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg23) (by exact @boundg338) (by decide) (by decide)

def g354p1 : Rule (edge g354) :=
  labelled_rule g354 g23 g340 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg340) (by decide) (by decide)

def g355p1 : Rule (edge g355) :=
  labelled_rule g355 g23 g343 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg23) (by exact @boundg343) (by decide) (by decide)

def g356p1 : Rule (edge g356) :=
  labelled_rule g356 g23 g357 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg23) (by exact @boundg357) (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 7 :=
  LeafCertificates.relabel g358 g25 ([2, 1, 0, 4, 3, 5, 6]).get false (by decide) (by decide) (by exact @boundg25) (by decide)

theorem middle23 : PortOrder.Middle (edge g359) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g359) middle23grade 32 15 17 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (15,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g359) (edge g6) middle23grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg361 : Universal (edge g361) 10 :=
  combine_pieces g361 g362 g334 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    9 4 (by exact @boundg362) (by exact @boundg334) (by decide) (by decide)

theorem boundg365 : Universal (edge g365) 8 :=
  combine_pieces g365 g366 g49 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4]).get
    5 3 (by exact @boundg366) (by exact @boundg49) (by decide) (by decide)

theorem middle24 : PortOrder.Middle (edge g367) 34 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g367) middle24grade 34 16 18 {3}
    [(2,3,false,0), (16,3,true,0), (17,3,true,0), (4,3,false,0), (5,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (15,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g367) (edge g6) middle24grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g370p1 : Rule (edge g370) :=
  labelled_rule g370 g2 g23 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inr (.inl 1)]).get
    4 2 (by exact @boundg2) (by exact @boundg23) (by decide) (by decide)

theorem middle25 : PortOrder.Middle (edge g373) 32 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge g373) middle25grade 32 15 18 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (10,0,true,0), (15,0,true,0), (8,7,false,0), (11,10,false,0), (9,8,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,10,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g373) (edge g6) middle25grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg374 : Universal (edge g374) 17 :=
  combine_pieces g374 g375 g376 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 9 (by exact @boundg375) (by exact @boundg376) (by decide) (by decide)

theorem boundg383 : Universal (edge g383) 10 :=
  combine_pieces g383 g384 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5]).get
    10 1 (by exact @boundg384) (by exact @boundg6) (by decide) (by decide)

theorem boundg386 : Universal (edge g386) 18 :=
  combine_pieces g386 g387 g376 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 9 (by exact @boundg387) (by exact @boundg376) (by decide) (by decide)

theorem boundg388 : Universal (edge g388) 16 :=
  combine_pieces g388 g382 g6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    16 1 (by exact @boundg382) (by exact @boundg6) (by decide) (by decide)

theorem middle26 : PortOrder.Middle (edge g389) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g389) middle26grade 32 15 17 {11}
    [(10,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (0,10,false,0), (1,0,true,0), (15,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (16,11,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g389) (edge g6) middle26grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg392 : Universal (edge g392) 6 :=
  LeafCertificates.relabel g392 g120 ([1, 0, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg120) (by decide)

def g391p0 : Rule (edge g391) :=
  labelled_rule g391 g1 g393 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @boundg1) (by exact @boundg393) (by decide) (by decide)

theorem boundg394 : Universal (edge g394) 18 :=
  combine_pieces g394 g382 g393 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    16 9 (by exact @boundg382) (by exact @boundg393) (by decide) (by decide)

theorem boundg396 : Universal (edge g396) 17 :=
  combine_pieces g396 g397 g376 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 9 (by exact @boundg397) (by exact @boundg376) (by decide) (by decide)

noncomputable def a60 : PortOrder.Rule (edge g395) :=
  PortOrder.labelled g395 (PortOrder.four 1 6 8 0) (PortOrder.four 1 10 9 0) (PortOrder.four 15 10 15 0)
    (PortOrder.forests g6 g384 g376 g1) (PortOrder.four_bounds g6 g384 g376 g1 (by exact @boundg6) (by exact @boundg384) (by exact @boundg376) (by exact @boundg1))
    a60roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g395.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g384 g376 g1) p)) (a60roles e.1) (a60roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a61 : PortOrder.Rule (edge g395) :=
  PortOrder.labelled g395 (PortOrder.four 1 9 4 1) (PortOrder.four 1 16 6 1) (PortOrder.four 14 16 15 15)
    (PortOrder.forests g6 g382 g45 g6) (PortOrder.four_bounds g6 g382 g45 g6 (by exact @boundg6) (by exact @boundg382) (by exact @boundg45) (by exact @boundg6))
    a61roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g395.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g382 g45 g6) p)) (a61roles e.1) (a61roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a62 : PortOrder.Rule (edge g395) :=
  PortOrder.labelled g395 (PortOrder.four 0 4 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests g1 g398 g399 g1) (PortOrder.four_bounds g1 g398 g399 g1 (by exact @boundg1) (by exact @boundg398) (by exact @boundg399) (by exact @boundg1))
    a62roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g395.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g398 g399 g1) p)) (a62roles e.1) (a62roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle27 : PortOrder.Middle (edge g400) 32 15 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge g400) middle27grade 32 15 17 {11}
    [(10,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (16,11,false,0), (0,10,false,0), (1,0,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (15,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g400) (edge g6) middle27grade {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg401 : Universal (edge g401) 17 :=
  combine_pieces g401 g402 g376 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 9 (by exact @boundg402) (by exact @boundg376) (by decide) (by decide)

theorem middle28 : PortOrder.Middle (edge g404) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g404) middle28grade 18 7 9 {6}
    [(5,6,true,0), (7,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,3,true,0), (8,6,true,0), (9,6,true,0), (10,0,false,0), (11,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g404) (edge g6) middle28grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg405 : Universal (edge g405) 10 :=
  combine_pieces g405 g406 g341 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg406) (by exact @boundg341) (by decide) (by decide)

theorem boundg407 : Universal (edge g407) 11 :=
  combine_pieces g407 g408 g409 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inl 4]).get
    7 6 (by exact @boundg408) (by exact @boundg409) (by decide) (by decide)

theorem boundg412 : Universal (edge g412) 14 :=
  combine_pieces g412 g413 g6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 1 (by exact @boundg413) (by exact @boundg6) (by decide) (by decide)

theorem middle30 : PortOrder.Middle (edge g419) 15 7 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g419) middle30grade 15 7 7 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,false,0), (0,1,true,0), (7,1,true,0), (8,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g419) (edge g6) middle30grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g419p1 : Rule (edge g419) :=
  labelled_rule g419 g1 g420 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg420) (by decide) (by decide)

def g419p2 : Rule (edge g419) :=
  labelled_rule g419 g421 g1 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg421) (by exact @boundg1) (by decide) (by decide)

theorem boundg423 : Universal (edge g423) 15 :=
  combine_pieces g423 g424 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg424) (by exact @boundg43) (by decide) (by decide)

theorem boundg429 : Universal (edge g429) 16 :=
  combine_pieces g429 g430 g43 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 6 (by exact @boundg430) (by exact @boundg43) (by decide) (by decide)

def g435p3 : Rule (edge g435) :=
  labelled_rule g435 g6 g436 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg436) (by decide) (by decide)

theorem boundg437 : Universal (edge g437) 9 :=
  combine_pieces g437 g406 g23 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inl 5]).get
    9 2 (by exact @boundg406) (by exact @boundg23) (by decide) (by decide)

def g440p3 : Rule (edge g440) :=
  labelled_rule g440 g23 g436 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg436) (by decide) (by decide)

theorem middle33 : PortOrder.Middle (edge g447) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g447) middle33grade 16 7 8 {0}
    [(1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,0,true,0), (9,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g447) (edge g6) middle33grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg448 : Universal (edge g448) 9 :=
  combine_pieces g448 g449 g450 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @boundg449) (by exact @boundg450) (by decide) (by decide)

theorem boundg451 : Universal (edge g451) 9 :=
  combine_pieces g451 g45 g452 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @boundg45) (by exact @boundg452) (by decide) (by decide)

theorem boundg454 : Universal (edge g454) 15 :=
  combine_pieces g454 g424 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    14 6 (by exact @boundg424) (by exact @boundg69) (by decide) (by decide)

theorem boundg456 : Universal (edge g456) 16 :=
  combine_pieces g456 g430 g69 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    15 6 (by exact @boundg430) (by exact @boundg69) (by decide) (by decide)

theorem boundg465 : Universal (edge g465) 14 :=
  combine_pieces g465 g466 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg466) (by exact @boundg29) (by decide) (by decide)

noncomputable def a76 : PortOrder.Rule (edge g470) :=
  PortOrder.labelled g470 (PortOrder.four 0 11 3 1) (PortOrder.four 0 12 3 1) (PortOrder.four 0 12 14 15)
    (PortOrder.forests g1 g473 g49 g6) (PortOrder.four_bounds g1 g473 g49 g6 (by exact @boundg1) (by exact @boundg473) (by exact @boundg49) (by exact @boundg6))
    a76roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g470.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g473 g49 g6) p)) (a76roles e.1) (a76roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a77 : PortOrder.Rule (edge g475) :=
  PortOrder.labelled g475 (PortOrder.four 0 11 3 2) (PortOrder.four 0 12 3 2) (PortOrder.four 0 12 14 16)
    (PortOrder.forests g1 g473 g49 g23) (PortOrder.four_bounds g1 g473 g49 g23 (by exact @boundg1) (by exact @boundg473) (by exact @boundg49) (by exact @boundg23))
    a77roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g475.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g473 g49 g23) p)) (a77roles e.1) (a77roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg480 : Universal (edge g480) 14 :=
  combine_pieces g480 g481 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg481) (by exact @boundg29) (by decide) (by decide)

theorem boundg487 : Universal (edge g487) 7 :=
  LeafCertificates.relabel g487 g58 ([0, 1, 2, 6, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg58) (by decide)

theorem boundg488 : Universal (edge g488) 9 :=
  combine_pieces g488 g406 g102 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg406) (by exact @boundg102) (by decide) (by decide)

theorem boundg495 : Universal (edge g495) 14 :=
  combine_pieces g495 g496 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @boundg496) (by exact @boundg29) (by decide) (by decide)

def g501p4 : Rule (edge g501) :=
  labelled_rule g501 g6 g502 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0]).get
    1 7 (by exact @boundg6) (by exact @boundg502) (by decide) (by decide)

def g506p4 : Rule (edge g506) :=
  labelled_rule g506 g23 g502 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg23) (by exact @boundg502) (by decide) (by decide)

theorem middle34 : PortOrder.Middle (edge g510) 15 7 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g510) middle34grade 15 7 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g510) (edge g6) middle34grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g510p2 : Rule (edge g510) :=
  labelled_rule g510 g1 g511 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg511) (by decide) (by decide)

def g510p3 : Rule (edge g510) :=
  labelled_rule g510 g512 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @boundg512) (by exact @boundg1) (by decide) (by decide)

noncomputable def a87 : PortOrder.Rule (edge g513) :=
  PortOrder.labelled g513 (PortOrder.four 0 2 14 0) (PortOrder.four 0 2 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests g1 g23 g514 g1) (PortOrder.four_bounds g1 g23 g514 g1 (by exact @boundg1) (by exact @boundg23) (by exact @boundg514) (by exact @boundg1))
    a87roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g513.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g23 g514 g1) p)) (a87roles e.1) (a87roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle36 : PortOrder.Middle (edge g521) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g521) middle36grade 15 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (8,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g521) (edge g6) middle36grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g521p2 : Rule (edge g521) :=
  labelled_rule g521 g1 g522 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg522) (by decide) (by decide)

theorem boundg523 : Universal (edge g523) 9 :=
  combine_pieces g523 g45 g524 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    6 5 (by exact @boundg45) (by exact @boundg524) (by decide) (by decide)

theorem middle37 : PortOrder.Middle (edge g527) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g527) middle37grade 14 6 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,4,true,0), (8,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g527) (edge g6) middle37grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g527p4 : Rule (edge g527) :=
  labelled_rule g527 g1 g528 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg1) (by exact @boundg528) (by decide) (by decide)

def g527p3 : Rule (edge g527) :=
  labelled_rule g527 g479 g6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0)]).get
    8 1 (by exact @boundg479) (by exact @boundg6) (by decide) (by decide)

theorem boundg529 : Universal (edge g529) 10 :=
  combine_pieces g529 g530 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @boundg530) (by exact @boundg6) (by decide) (by decide)

theorem middle38 : PortOrder.Middle (edge g533) 15 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g533) middle38grade 15 7 8 {3}
    [(2,3,false,0), (4,3,false,0), (1,2,true,0), (5,4,true,0), (6,4,true,0), (0,1,false,0), (7,4,true,0), (8,3,true,0), (9,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g533) (edge g6) middle38grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g533p4 : Rule (edge g533) :=
  labelled_rule g533 g1 g534 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg1) (by exact @boundg534) (by decide) (by decide)

def g533p3 : Rule (edge g533) :=
  labelled_rule g533 g479 g23 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1)]).get
    8 2 (by exact @boundg479) (by exact @boundg23) (by decide) (by decide)

theorem boundg535 : Universal (edge g535) 11 :=
  combine_pieces g535 g536 g6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @boundg536) (by exact @boundg6) (by decide) (by decide)

def g559p1 : Rule (edge g559) :=
  labelled_rule g559 g6 g561 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg6) (by exact @boundg561) (by decide) (by decide)

theorem boundg562 : Universal (edge g562) 9 :=
  combine_pieces g562 g406 g49 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    9 3 (by exact @boundg406) (by exact @boundg49) (by decide) (by decide)

noncomputable def a100 : PortOrder.Rule (edge g557) :=
  PortOrder.labelled g557 (PortOrder.four 1 3 11 0) (PortOrder.four 1 3 13 0) (PortOrder.four 1 15 14 0)
    (PortOrder.forests g6 g49 g563 g1) (PortOrder.four_bounds g6 g49 g563 g1 (by exact @boundg6) (by exact @boundg49) (by exact @boundg563) (by exact @boundg1))
    a100roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g557.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g49 g563 g1) p)) (a100roles e.1) (a100roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g566p1 : Rule (edge g566) :=
  labelled_rule g566 g23 g561 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg23) (by exact @boundg561) (by decide) (by decide)

noncomputable def a101 : PortOrder.Rule (edge g564) :=
  PortOrder.labelled g564 (PortOrder.four 2 3 11 0) (PortOrder.four 2 3 13 0) (PortOrder.four 2 16 15 0)
    (PortOrder.forests g23 g49 g563 g1) (PortOrder.four_bounds g23 g49 g563 g1 (by exact @boundg23) (by exact @boundg49) (by exact @boundg563) (by exact @boundg1))
    a101roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g564.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g49 g563 g1) p)) (a101roles e.1) (a101roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle39 : PortOrder.Middle (edge g574) 13 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g574) middle39grade 13 6 7 {2}
    [(0,2,false,0), (3,2,false,0), (5,2,false,0), (1,0,true,0), (4,3,true,0), (6,5,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g574) (edge g6) middle39grade {2} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg575 : Universal (edge g575) 7 :=
  combine_pieces g575 g576 g577 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2]).get
    3 4 (by exact @boundg576) (by exact @boundg577) (by decide) (by decide)

theorem boundg578 : Universal (edge g578) 8 :=
  combine_pieces g578 g579 g317 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1]).get
    8 2 (by exact @boundg579) (by exact @boundg317) (by decide) (by decide)

noncomputable def a105 : PortOrder.Rule (edge g580) :=
  PortOrder.labelled g580 (PortOrder.four 0 11 3 1) (PortOrder.four 0 13 3 1) (PortOrder.four 0 13 15 12)
    (PortOrder.forests g1 g584 g49 g6) (PortOrder.four_bounds g1 g584 g49 g6 (by exact @boundg1) (by exact @boundg584) (by exact @boundg49) (by exact @boundg6))
    a105roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g580.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g584 g49 g6) p)) (a105roles e.1) (a105roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a106 : PortOrder.Rule (edge g585) :=
  PortOrder.labelled g585 (PortOrder.four 0 11 3 2) (PortOrder.four 0 13 3 2) (PortOrder.four 0 13 16 13)
    (PortOrder.forests g1 g584 g49 g23) (PortOrder.four_bounds g1 g584 g49 g23 (by exact @boundg1) (by exact @boundg584) (by exact @boundg49) (by exact @boundg23))
    a106roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g585.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g584 g49 g23) p)) (a106roles e.1) (a106roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

def g590p2 : Rule (edge g590) :=
  labelled_rule g590 g591 g6 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0)]).get
    6 1 (by exact @boundg591) (by exact @boundg6) (by decide) (by decide)

def g592p1 : Rule (edge g592) :=
  labelled_rule g592 g593 g6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0)]).get
    5 1 (by exact @boundg593) (by exact @boundg6) (by decide) (by decide)

def g592p3 : Rule (edge g592) :=
  labelled_rule g592 g594 g1 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5]).get
    8 0 (by exact @boundg594) (by exact @boundg1) (by decide) (by decide)

theorem boundg602 : Universal (edge g602) 16 :=
  combine_pieces g602 g603 g5 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @boundg603) (by exact @boundg5) (by decide) (by decide)

noncomputable def a111 : PortOrder.Rule (edge g604) :=
  PortOrder.labelled g604 (PortOrder.four 1 3 11 0) (PortOrder.four 1 3 14 0) (PortOrder.four 1 15 15 0)
    (PortOrder.forests g6 g49 g608 g1) (PortOrder.four_bounds g6 g49 g608 g1 (by exact @boundg6) (by exact @boundg49) (by exact @boundg608) (by exact @boundg1))
    a111roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g604.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g6 g49 g608 g1) p)) (a111roles e.1) (a111roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a112 : PortOrder.Rule (edge g609) :=
  PortOrder.labelled g609 (PortOrder.four 2 3 11 0) (PortOrder.four 2 3 14 0) (PortOrder.four 2 16 16 0)
    (PortOrder.forests g23 g49 g608 g1) (PortOrder.four_bounds g23 g49 g608 g1 (by exact @boundg23) (by exact @boundg49) (by exact @boundg608) (by exact @boundg1))
    a112roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g609.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g23 g49 g608 g1) p)) (a112roles e.1) (a112roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle40 : PortOrder.Middle (edge g637) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g637) middle40grade 18 8 9 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (6,3,true,0), (10,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g637) (edge g6) middle40grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg638 : Universal (edge g638) 10 :=
  combine_pieces g638 g639 g640 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inl 4]).get
    7 5 (by exact @boundg639) (by exact @boundg640) (by decide) (by decide)

theorem boundg641 : Universal (edge g641) 10 :=
  combine_pieces g641 g642 g49 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @boundg642) (by exact @boundg49) (by decide) (by decide)

noncomputable def a120 : PortOrder.Rule (edge g633) :=
  PortOrder.labelled g633 (PortOrder.four 0 11 3 1) (PortOrder.four 0 14 3 1) (PortOrder.four 0 14 15 12)
    (PortOrder.forests g1 g644 g49 g6) (PortOrder.four_bounds g1 g644 g49 g6 (by exact @boundg1) (by exact @boundg644) (by exact @boundg49) (by exact @boundg6))
    a120roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g633.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g644 g49 g6) p)) (a120roles e.1) (a120roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem middle41 : PortOrder.Middle (edge g648) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g648) middle41grade 18 7 9 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (5,3,true,0), (6,3,true,0), (10,3,false,0), (11,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g648) (edge g6) middle41grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg649 : Universal (edge g649) 11 :=
  combine_pieces g649 g650 g640 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inl 4, .inl 5]).get
    9 5 (by exact @boundg650) (by exact @boundg640) (by decide) (by decide)

noncomputable def a121 : PortOrder.Rule (edge g645) :=
  PortOrder.labelled g645 (PortOrder.four 0 11 3 2) (PortOrder.four 0 14 3 2) (PortOrder.four 0 14 14 16)
    (PortOrder.forests g1 g644 g49 g23) (PortOrder.four_bounds g1 g644 g49 g23 (by exact @boundg1) (by exact @boundg644) (by exact @boundg49) (by exact @boundg23))
    a121roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g645.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g644 g49 g23) p)) (a121roles e.1) (a121roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle42 : PortOrder.Middle (edge g667) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g667) middle42grade 20 8 11 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (7,2,false,0), (0,1,true,0), (8,7,true,0), (9,7,true,0), (10,0,false,0), (5,3,true,0), (6,3,true,0), (11,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g667) (edge g6) middle42grade {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg668 : Universal (edge g668) 12 :=
  combine_pieces g668 g639 g669 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4]).get
    7 7 (by exact @boundg639) (by exact @boundg669) (by decide) (by decide)

theorem boundg670 : Universal (edge g670) 12 :=
  combine_pieces g670 g671 g49 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 3 (by exact @boundg671) (by exact @boundg49) (by decide) (by decide)

noncomputable def a126 : PortOrder.Rule (edge g664) :=
  PortOrder.labelled g664 (PortOrder.four 0 11 3 1) (PortOrder.four 0 14 3 1) (PortOrder.four 0 14 15 12)
    (PortOrder.forests g1 g674 g49 g6) (PortOrder.four_bounds g1 g674 g49 g6 (by exact @boundg1) (by exact @boundg674) (by exact @boundg49) (by exact @boundg6))
    a126roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g664.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g674 g49 g6) p)) (a126roles e.1) (a126roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a127 : PortOrder.Rule (edge g675) :=
  PortOrder.labelled g675 (PortOrder.four 0 11 3 2) (PortOrder.four 0 14 3 2) (PortOrder.four 0 14 16 13)
    (PortOrder.forests g1 g674 g49 g23) (PortOrder.four_bounds g1 g674 g49 g23 (by exact @boundg1) (by exact @boundg674) (by exact @boundg49) (by exact @boundg23))
    a127roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g675.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g674 g49 g23) p)) (a127roles e.1) (a127roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem boundg678 : Universal (edge g678) 14 :=
  combine_pieces g678 g679 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @boundg679) (by exact @boundg29) (by decide) (by decide)

theorem boundg681 : Universal (edge g681) 15 :=
  combine_pieces g681 g682 g29 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @boundg682) (by exact @boundg29) (by decide) (by decide)

def g695p1 : Rule (edge g695) :=
  labelled_rule g695 g696 g6 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg696) (by exact @boundg6) (by decide) (by decide)

theorem middle43 : PortOrder.Middle (edge g698) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g698) middle43grade 18 8 9 {6}
    [(5,6,true,0), (7,6,true,0), (0,5,false,0), (9,5,false,0), (1,0,true,0), (2,1,false,0), (4,1,false,0), (3,2,true,0), (8,6,true,0), (10,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g698) (edge g6) middle43grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg6) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg699 : Universal (edge g699) 10 :=
  combine_pieces g699 g700 g191 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    8 5 (by exact @boundg700) (by exact @boundg191) (by decide) (by decide)

theorem boundg701 : Universal (edge g701) 10 :=
  combine_pieces g701 g39 g305 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5]).get
    8 4 (by exact @boundg39) (by exact @boundg305) (by decide) (by decide)

noncomputable def a134 : PortOrder.Rule (edge g693) :=
  PortOrder.labelled g693 (PortOrder.four 0 10 4 1) (PortOrder.four 0 13 4 1) (PortOrder.four 0 13 15 11)
    (PortOrder.forests g1 g702 g305 g6) (PortOrder.four_bounds g1 g702 g305 g6 (by exact @boundg1) (by exact @boundg702) (by exact @boundg305) (by exact @boundg6))
    a134roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g693.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g1 g702 g305 g6) p)) (a134roles e.1) (a134roles e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem boundg720 : Universal (edge g720) 18 :=
  combine_pieces g720 g721 g722 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @boundg721) (by exact @boundg722) (by decide) (by decide)

def g719p0 : Rule (edge g719) :=
  labelled_rule g719 g723 g724 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 16 (by exact @boundg723) (by exact @boundg724) (by decide) (by decide)

theorem boundg726 : Universal (edge g726) 18 :=
  combine_pieces g726 g721 g452 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @boundg721) (by exact @boundg452) (by decide) (by decide)

theorem boundg727 : Universal (edge g727) 7 :=
  LeafCertificates.relabel g727 g289 ([0, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg289) (by decide)

theorem boundg735 : Universal (edge g735) 9 :=
  combine_pieces g735 g408 g334 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg408) (by exact @boundg334) (by decide) (by decide)

theorem boundg741 : Universal (edge g741) 15 :=
  combine_pieces g741 g496 g639 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    14 7 (by exact @boundg496) (by exact @boundg639) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.ShortGaps

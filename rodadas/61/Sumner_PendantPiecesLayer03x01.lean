import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer02x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem case028385220v2o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra028385220v2o t≤extra) :
    Universal (PendantPivot.Growth (edge g0) 2 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g0)) (p:=2) (edge g1) roots028385220v2o 1
    ⟨label028385220v2o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=14) (a:=1+r) (t:=t) (extra:=extra) (edge g1) roots028385220v2o (by exact @boundg1)
    (by omega) (by decide) (fun h => by exact @short028385220v2o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385220v2o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case028385221v2o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra028385221v2o t≤extra) :
    Universal (PendantPivot.Growth (edge g2) 2 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g2)) (p:=2) (edge g3) roots028385221v2o 1
    ⟨label028385221v2o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=14) (a:=1+r) (t:=t) (extra:=extra) (edge g3) roots028385221v2o (by exact @boundg3)
    (by omega) (by decide) (fun h => by exact @short028385221v2o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385221v2o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem pruned028385228v2on0 : Universal (PendantPivot.Forward (edge g5) roots028385228v2o 0) 26 :=
  PendantPivot.pruned_certificate (edge g5) roots028385228v2o g6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed028385228v2on0e0)

theorem pruned028385229v2on0 : Universal (PendantPivot.Forward (edge g8) roots028385229v2o 0) 26 :=
  PendantPivot.pruned_certificate (edge g8) roots028385229v2o g9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed028385229v2on0e0)

theorem fixed028385236v0on0e0 : Universal (edge g12) 28 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge g12) 28 _ R ht size
  intro U _ R ht size
  exact rootfixed028385236v0on0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg15 : Universal (edge g15) 16 :=
  combine_pieces g15 g16 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    9 9 (by exact @boundg16) (by exact @boundg17) (by decide) (by decide)

def g20p2 : Rule (edge g20) :=
  labelled_rule g20 g22 g23 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg22) (by exact @boundg23) (by decide) (by decide)

def g20p0 : Rule (edge g20) :=
  labelled_rule g20 g14 g17 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg17) (by decide) (by decide)

theorem middle0 : PortOrder.Middle (edge g25) 24 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g25) middle0grade 24 9 14 {8}
    [(7,8,false,0), (9,8,false,0), (0,7,true,0), (13,7,false,0), (1,0,false,0), (14,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,1,false,0), (10,8,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g25) (edge g19) middle0grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg26 : Universal (edge g26) 15 :=
  combine_pieces g26 g27 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 9 (by exact @boundg27) (by exact @boundg17) (by decide) (by decide)

theorem middle1 : PortOrder.Middle (edge g31) 22 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g31) middle1grade 22 8 13 {7}
    [(6,7,false,0), (8,7,false,0), (0,6,true,0), (1,0,false,0), (13,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (12,6,false,0), (9,7,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g31) (edge g19) middle1grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg33 : Universal (edge g33) 7 :=
  LeafCertificates.relabel g33 g21 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg21) (by decide)

def g35p0 : Rule (edge g35) :=
  labelled_rule g35 g14 g36 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 7 (by exact @boundg14) (by exact @boundg36) (by decide) (by decide)

def g35p2 : Rule (edge g35) :=
  labelled_rule g35 g22 g37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2)]).get
    3 4 (by exact @boundg22) (by exact @boundg37) (by decide) (by decide)

noncomputable def a0 : PortOrder.Rule (edge g13) :=
  PortOrder.labelled g13 (PortOrder.four 0 8 5 1) (PortOrder.four 0 9 7 1) (PortOrder.four 0 14 7 14)
    (PortOrder.forests g14 g17 g21 g19) (PortOrder.four_bounds g14 g17 g21 g19 (by exact @boundg14) (by exact @boundg17) (by exact @boundg21) (by exact @boundg19))
    a0roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g17 g21 g19) p)) (a0roles e.1) (a0roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem pruned329254970v0in0 : Universal (PendantPivot.Forward (edge g39) roots329254970v0i 0) 26 :=
  PendantPivot.pruned_certificate (edge g39) roots329254970v0i g40 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed329254970v0in0e0)

theorem boundg42 : Universal (edge g42) 16 :=
  combine_pieces g42 g43 g44 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    12 8 (by exact @boundg43) (by exact @boundg44) (by decide) (by decide)

theorem boundg47 : Universal (edge g47) 9 :=
  combine_pieces g47 g48 g49 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3]).get
    8 4 (by exact @boundg48) (by exact @boundg49) (by decide) (by decide)

def g46p4 : Rule (edge g46) :=
  labelled_rule g46 g50 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 4]).get
    5 4 (by exact @boundg50) (by exact @boundg45) (by decide) (by decide)

theorem boundg52 : Universal (edge g52) 16 :=
  combine_pieces g52 g43 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 8 (by exact @boundg43) (by exact @boundg53) (by decide) (by decide)

def g56p0 : Rule (edge g56) :=
  labelled_rule g56 g14 g53 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @boundg14) (by exact @boundg53) (by decide) (by decide)

def g56p1 : Rule (edge g56) :=
  labelled_rule g56 g37 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    4 4 (by exact @boundg37) (by exact @boundg45) (by decide) (by decide)

theorem boundg57 : Universal (edge g57) 8 :=
  LeafCertificates.relabel g57 g48 ([0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg48) (by decide)

theorem middle2 : PortOrder.Middle (edge g58) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g58) middle2grade 26 12 14 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (8,0,true,0), (13,0,true,0), (14,0,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g58) (edge g19) middle2grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg59 : Universal (edge g59) 15 :=
  combine_pieces g59 g60 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    10 8 (by exact @boundg60) (by exact @boundg53) (by decide) (by decide)

theorem boundg62 : Universal (edge g62) 10 :=
  combine_pieces g62 g60 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @boundg60) (by exact @boundg55) (by decide) (by decide)

def g61p2 : Rule (edge g61) :=
  labelled_rule g61 g45 g63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg45) (by exact @boundg63) (by decide) (by decide)

theorem middle3 : PortOrder.Middle (edge g64) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g64) middle3grade 24 11 13 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (12,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g64) (edge g19) middle3grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg65 : Universal (edge g65) 14 :=
  combine_pieces g65 g66 g53 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 8 (by exact @boundg66) (by exact @boundg53) (by decide) (by decide)

theorem boundg68 : Universal (edge g68) 9 :=
  combine_pieces g68 g66 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    9 2 (by exact @boundg66) (by exact @boundg55) (by decide) (by decide)

theorem boundg69 : Universal (edge g69) 6 :=
  LeafCertificates.relabel g69 g29 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg29) (by decide)

theorem boundg71 : Universal (edge g71) 19 :=
  combine_pieces g71 g72 g72 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 12 (by exact @boundg72) (by exact @boundg72) (by decide) (by decide)

theorem fixed028385209v0on0e0 : Universal (edge g73) 28 := by
  intro V _ R ht size
  exact rootfixed028385209v0on0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed028385209v0on1e0 : Universal (edge g74) 30 := by
  intro V _ R ht size
  exact rootfixed028385209v0on1e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed028385209v0on2e0 : Universal (edge g75) 32 := by
  intro V _ R ht size
  exact rootfixed028385209v0on2e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed028385209v0on3e0 : Universal (edge g76) 34 := by
  intro V _ R ht size
  exact rootfixed028385209v0on3e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed028385209v0on4e0 : Universal (edge g77) 36 := by
  intro V _ R ht size
  exact rootfixed028385209v0on4e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g80p0 : Rule (edge g80) :=
  labelled_rule g80 g14 g81 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg14) (by exact @boundg81) (by decide) (by decide)

theorem fixed029982737v0on0e0 : Universal (edge g82) 28 := by
  intro V _ R ht size
  exact rootfixed029982737v0on0e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed029982737v0on1e0 : Universal (edge g83) 30 := by
  intro V _ R ht size
  exact rootfixed029982737v0on1e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed029982737v0on2e0 : Universal (edge g84) 32 := by
  intro V _ R ht size
  exact rootfixed029982737v0on2e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed029982737v0on3e0 : Universal (edge g85) 34 := by
  intro V _ R ht size
  exact rootfixed029982737v0on3e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed029982737v0on4e0 : Universal (edge g86) 36 := by
  intro V _ R ht size
  exact rootfixed029982737v0on4e0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

def g89p1 : Rule (edge g89) :=
  labelled_rule g89 g45 g66 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 9 (by exact @boundg45) (by exact @boundg66) (by decide) (by decide)

def g90p2 : Rule (edge g90) :=
  labelled_rule g90 g14 g91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg14) (by exact @boundg91) (by decide) (by decide)

def g90p1 : Rule (edge g90) :=
  labelled_rule g90 g22 g66 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 9 (by exact @boundg22) (by exact @boundg66) (by decide) (by decide)

def g101p0 : Rule (edge g101) :=
  labelled_rule g101 g14 g98 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg14) (by exact @boundg98) (by decide) (by decide)

theorem middle4 : PortOrder.Middle (edge g102) 21 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g102) middle4grade 21 7 10 {0}
    [(1,0,true,0), (2,0,true,0), (3,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (4,1,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g102) (edge g19) middle4grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg103 : Universal (edge g103) 11 :=
  combine_pieces g103 g66 g98 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2, .inr 3, .inr 4]).get
    9 5 (by exact @boundg66) (by exact @boundg98) (by decide) (by decide)

def g109p0 : Rule (edge g109) :=
  labelled_rule g109 g14 g106 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg14) (by exact @boundg106) (by decide) (by decide)

def g119p0 : Rule (edge g119) :=
  labelled_rule g119 g14 g116 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg116) (by decide) (by decide)

theorem middle5 : PortOrder.Middle (edge g130) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g130) middle5grade 17 5 8 {1}
    [(0,1,true,0), (5,1,true,0), (2,1,false,0), (3,1,false,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (4,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g130) (edge g19) middle5grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g130p1 : Rule (edge g130) :=
  labelled_rule g130 g22 g133 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @boundg22) (by exact @boundg133) (by decide) (by decide)

def g134p1 : Rule (edge g134) :=
  labelled_rule g134 g55 g133 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg55) (by exact @boundg133) (by decide) (by decide)

def g134p5 : Rule (edge g134) :=
  labelled_rule g134 g45 g135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg45) (by exact @boundg135) (by decide) (by decide)

def g134p6 : Rule (edge g134) :=
  labelled_rule g134 g14 g136 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg136) (by decide) (by decide)

theorem boundg141 : Universal (edge g141) 9 :=
  combine_pieces g141 g142 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 2 (by exact @boundg142) (by exact @boundg55) (by decide) (by decide)

def g140p4 : Rule (edge g140) :=
  labelled_rule g140 g22 g143 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 6 (by exact @boundg22) (by exact @boundg143) (by decide) (by decide)

theorem middle6 : PortOrder.Middle (edge g150) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g150) middle6grade 20 7 10 {0}
    [(1,0,true,0), (2,0,true,0), (3,0,true,0), (9,0,true,0), (10,0,true,0), (4,1,false,0), (8,4,true,0), (11,0,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g150) (edge g19) middle6grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg151 : Universal (edge g151) 11 :=
  combine_pieces g151 g142 g98 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 2, .inr 3, .inr 4]).get
    9 5 (by exact @boundg142) (by exact @boundg98) (by decide) (by decide)

theorem middle7 : PortOrder.Middle (edge g160) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g160) middle7grade 16 4 8 {1}
    [(0,1,true,0), (4,1,true,0), (5,1,true,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (2,1,false,0), (3,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g160) (edge g19) middle7grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg163 : Universal (edge g163) 7 :=
  LeafCertificates.relabel g163 g135 ([1, 2, 3, 0, 4]).get false (by decide) (by decide) (by exact @boundg135) (by decide)

theorem middle8 : PortOrder.Middle (edge g184) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g184) middle8grade 17 5 8 {1}
    [(0,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,true,0), (6,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g184) (edge g19) middle8grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg185 : Universal (edge g185) 9 :=
  combine_pieces g185 g66 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @boundg66) (by exact @boundg22) (by decide) (by decide)

def g184p0 : Rule (edge g184) :=
  labelled_rule g184 g186 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg186) (by exact @boundg14) (by decide) (by decide)

noncomputable def a13 : PortOrder.Rule (edge g191) :=
  PortOrder.labelled g191 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g186 g14) (PortOrder.four_bounds g14 g22 g186 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg186) (by exact @boundg14))
    a13roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g191.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g186 g14) p)) (a13roles e.1) (a13roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a14 : PortOrder.Rule (edge g192) :=
  PortOrder.labelled g192 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g186 g14) (PortOrder.four_bounds g14 g45 g186 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg186) (by exact @boundg14))
    a14roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g192.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g186 g14) p)) (a14roles e.1) (a14roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a15 : PortOrder.Rule (edge g193) :=
  PortOrder.labelled g193 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g186 g14) (PortOrder.four_bounds g14 g98 g186 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg186) (by exact @boundg14))
    a15roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g193.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g186 g14) p)) (a15roles e.1) (a15roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle9 : PortOrder.Middle (edge g197) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g197) middle9grade 20 7 10 {0}
    [(1,0,true,0), (7,0,true,0), (8,0,true,0), (2,1,false,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (3,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g197) (edge g19) middle9grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg204 : Universal (edge g204) 10 :=
  combine_pieces g204 g66 g45 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @boundg66) (by exact @boundg45) (by decide) (by decide)

noncomputable def a16 : PortOrder.Rule (edge g203) :=
  PortOrder.labelled g203 (PortOrder.four 4 0 5 0) (PortOrder.four 4 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests g45 g14 g48 g14) (PortOrder.four_bounds g45 g14 g48 g14 (by exact @boundg45) (by exact @boundg14) (by exact @boundg48) (by exact @boundg14))
    a16roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g203.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g45 g14 g48 g14) p)) (a16roles e.1) (a16roles e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a28 : PortOrder.Rule (edge g263) :=
  PortOrder.labelled g263 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests g14 g45 g264 g14) (PortOrder.four_bounds g14 g45 g264 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg264) (by exact @boundg14))
    a28roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g263.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g264 g14) p)) (a28roles e.1) (a28roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem middle10 : PortOrder.Middle (edge g273) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g273) middle10grade 18 6 9 {1}
    [(0,1,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g273) (edge g19) middle10grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle11 : PortOrder.Middle (edge g300) 17 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g300) middle11grade 17 5 9 {6}
    [(0,6,true,0), (7,6,true,0), (1,0,false,0), (2,1,true,0), (3,1,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g300) (edge g19) middle11grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg302 : Universal (edge g302) 9 :=
  LeafCertificates.relabel g302 g142 ([2, 1, 3, 4, 0, 5]).get true (by decide) (by decide) (by exact @boundg142) (by decide)

theorem middle12 : PortOrder.Middle (edge g311) 19 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g311) middle12grade 19 6 10 {0}
    [(1,0,true,0), (7,0,true,0), (8,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (5,2,false,0), (6,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g311) (edge g19) middle12grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle13 : PortOrder.Middle (edge g317) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g317) middle13grade 18 6 9 {1}
    [(0,1,true,0), (6,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,6,true,0), (2,1,true,0), (3,1,false,0), (4,1,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g317) (edge g19) middle13grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg319 : Universal (edge g319) 12 :=
  LeafCertificates.relabel g319 g186 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg186) (by decide)

theorem middle14 : PortOrder.Middle (edge g355) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g355) middle14grade 17 5 8 {1}
    [(0,1,true,0), (5,1,true,0), (2,1,false,0), (6,0,false,0), (10,6,true,0), (3,1,false,0), (4,1,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g355) (edge g19) middle14grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g355p1 : Rule (edge g355) :=
  labelled_rule g355 g22 g357 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 9 (by exact @boundg22) (by exact @boundg357) (by decide) (by decide)

theorem boundg359 : Universal (edge g359) 7 :=
  combine_pieces g359 g135 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0]).get
    7 1 (by exact @boundg135) (by exact @boundg19) (by decide) (by decide)

def g360p4 : Rule (edge g360) :=
  labelled_rule g360 g22 g361 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg22) (by exact @boundg361) (by decide) (by decide)

def g360p1 : Rule (edge g360) :=
  labelled_rule g360 g19 g357 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @boundg19) (by exact @boundg357) (by decide) (by decide)

def g358p1 : Rule (edge g358) :=
  labelled_rule g358 g55 g357 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 9 (by exact @boundg55) (by exact @boundg357) (by decide) (by decide)

theorem middle15 : PortOrder.Middle (edge g379) 16 4 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g379) middle15grade 16 4 8 {1}
    [(0,1,true,0), (4,1,true,0), (6,0,false,0), (10,6,true,0), (5,1,true,0), (2,1,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (3,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g379) (edge g19) middle15grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg19) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

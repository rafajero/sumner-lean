import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer04x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem case028385228v2o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra028385228v2o t≤extra) :
    Universal (PendantPivot.Growth (edge g4) 2 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g4)) (p:=2) (edge g5) roots028385228v2o 2
    ⟨label028385228v2o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=14) (a:=2+r) (t:=t) (extra:=extra) (edge g5) roots028385228v2o (by exact @boundg5)
    (by omega) (by decide) (fun h => by exact @short028385228v2o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385228v2o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case028385229v2o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra028385229v2o t≤extra) :
    Universal (PendantPivot.Growth (edge g7) 2 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g7)) (p:=2) (edge g8) roots028385229v2o 2
    ⟨label028385229v2o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=14) (a:=2+r) (t:=t) (extra:=extra) (edge g8) roots028385229v2o (by exact @boundg8)
    (by omega) (by decide) (fun h => by exact @short028385229v2o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385229v2o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg18 : Universal (edge g18) 16 :=
  combine_pieces g18 g20 g21 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 7 (by exact @boundg20) (by exact @boundg21) (by decide) (by decide)

theorem boundg28 : Universal (edge g28) 15 :=
  combine_pieces g28 g20 g29 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @boundg20) (by exact @boundg29) (by decide) (by decide)

def g30p0 : Rule (edge g30) :=
  labelled_rule g30 g14 g32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg14) (by exact @boundg32) (by decide) (by decide)

theorem boundg34 : Universal (edge g34) 14 :=
  combine_pieces g34 g35 g21 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6]).get
    10 7 (by exact @boundg35) (by exact @boundg21) (by decide) (by decide)

theorem boundg46 : Universal (edge g46) 14 :=
  by_window ([g46p0, g46p4] : List (Rule (edge g46))).get 14 0 4 (by decide) (by decide)

theorem boundg54 : Universal (edge g54) 16 :=
  combine_pieces g54 g56 g57 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 8 (by exact @boundg56) (by exact @boundg57) (by decide) (by decide)

theorem boundg61 : Universal (edge g61) 14 :=
  by_window ([g61p0, g61p2] : List (Rule (edge g61))).get 14 0 7 (by decide) (by decide)

theorem boundg67 : Universal (edge g67) 13 :=
  by_window ([g67p0, g67p2] : List (Rule (edge g67))).get 13 0 6 (by decide) (by decide)

theorem short028385209v0o (j ext : ℕ) (h : 14+j<19) (ok : prunedExtra028385209v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g71) roots028385209v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385209v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385209v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385209v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385209v0on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385209v0on4 R ht (by omega)

theorem boundg79 : Universal (edge g79) 19 :=
  combine_pieces g79 g80 g80 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    12 12 (by exact @boundg80) (by exact @boundg80) (by decide) (by decide)

theorem short029982737v0o (j ext : ℕ) (h : 14+j<19) (ok : prunedExtra029982737v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g79) roots029982737v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned029982737v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned029982737v0on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned029982737v0on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned029982737v0on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned029982737v0on4 R ht (by omega)

theorem boundg90 : Universal (edge g90) 16 :=
  by_window ([g90p5, g90p2, g90p1] : List (Rule (edge g90))).get 16 0 7 (by decide) (by decide)

noncomputable def a2 : PortOrder.Rule (edge g94) :=
  PortOrder.labelled g94 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g14 g22 g95 g14) (PortOrder.four_bounds g14 g22 g95 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg95) (by exact @boundg14))
    a2roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g94.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g95 g14) p)) (a2roles e.1) (a2roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a3 : PortOrder.Rule (edge g96) :=
  PortOrder.labelled g96 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g14 g45 g95 g14) (PortOrder.four_bounds g14 g45 g95 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg95) (by exact @boundg14))
    a3roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g95 g14) p)) (a3roles e.1) (a3roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a4 : PortOrder.Rule (edge g97) :=
  PortOrder.labelled g97 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g14 g98 g95 g14) (PortOrder.four_bounds g14 g98 g95 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg95) (by exact @boundg14))
    a4roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g97.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g95 g14) p)) (a4roles e.1) (a4roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg100 : Universal (edge g100) 19 :=
  combine_pieces g100 g101 g95 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @boundg101) (by exact @boundg95) (by decide) (by decide)

theorem boundg104 : Universal (edge g104) 14 :=
  combine_pieces g104 g101 g57 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @boundg101) (by exact @boundg57) (by decide) (by decide)

noncomputable def a5 : PortOrder.Rule (edge g105) :=
  PortOrder.labelled g105 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g14 g106 g95 g14) (PortOrder.four_bounds g14 g106 g95 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg95) (by exact @boundg14))
    a5roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g105.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g95 g14) p)) (a5roles e.1) (a5roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg108 : Universal (edge g108) 20 :=
  combine_pieces g108 g109 g95 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @boundg109) (by exact @boundg95) (by decide) (by decide)

noncomputable def a6 : PortOrder.Rule (edge g110) :=
  PortOrder.labelled g110 (PortOrder.four 0 7 10 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests g14 g111 g95 g14) (PortOrder.four_bounds g14 g111 g95 g14 (by exact @boundg14) (by exact @boundg111) (by exact @boundg95) (by exact @boundg14))
    a6roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g110.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g111 g95 g14) p)) (a6roles e.1) (a6roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg113 : Universal (edge g113) 21 :=
  combine_pieces g113 g114 g95 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @boundg114) (by exact @boundg95) (by decide) (by decide)

noncomputable def a7 : PortOrder.Rule (edge g115) :=
  PortOrder.labelled g115 (PortOrder.four 0 8 10 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests g14 g116 g95 g14) (PortOrder.four_bounds g14 g116 g95 g14 (by exact @boundg14) (by exact @boundg116) (by exact @boundg95) (by exact @boundg14))
    a7roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g115.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g116 g95 g14) p)) (a7roles e.1) (a7roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg118 : Universal (edge g118) 22 :=
  combine_pieces g118 g119 g95 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @boundg119) (by exact @boundg95) (by decide) (by decide)

theorem boundg131 : Universal (edge g131) 12 :=
  combine_pieces g131 g57 g132 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg57) (by exact @boundg132) (by decide) (by decide)

def g130p2 : Rule (edge g130) :=
  labelled_rule g130 g14 g134 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg134) (by decide) (by decide)

def g137p1 : Rule (edge g137) :=
  labelled_rule g137 g138 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg138) (by exact @boundg14) (by decide) (by decide)

theorem boundg140 : Universal (edge g140) 12 :=
  by_window ([g140p0, g140p4] : List (Rule (edge g140))).get 12 0 6 (by decide) (by decide)

theorem boundg152 : Universal (edge g152) 13 :=
  combine_pieces g152 g101 g132 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @boundg101) (by exact @boundg132) (by decide) (by decide)

def g160p1 : Rule (edge g160) :=
  labelled_rule g160 g55 g161 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg55) (by exact @boundg161) (by decide) (by decide)

def g160p0 : Rule (edge g160) :=
  labelled_rule g160 g162 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg162) (by exact @boundg14) (by decide) (by decide)

def g164p1 : Rule (edge g164) :=
  labelled_rule g164 g19 g161 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg19) (by exact @boundg161) (by decide) (by decide)

theorem boundg165 : Universal (edge g165) 7 :=
  LeafCertificates.relabel g165 g132 ([1, 0, 4, 2, 3]).get true (by decide) (by decide) (by exact @boundg132) (by decide)

theorem boundg168 : Universal (edge g168) 14 :=
  combine_pieces g168 g57 g169 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg57) (by exact @boundg169) (by decide) (by decide)

def g170p4 : Rule (edge g170) :=
  labelled_rule g170 g55 g171 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg55) (by exact @boundg171) (by decide) (by decide)

def g170p0 : Rule (edge g170) :=
  labelled_rule g170 g14 g172 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg172) (by decide) (by decide)

noncomputable def a11 : PortOrder.Rule (edge g173) :=
  PortOrder.labelled g173 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g162 g14) (PortOrder.four_bounds g14 g22 g162 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg162) (by exact @boundg14))
    a11roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g173.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g162 g14) p)) (a11roles e.1) (a11roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a12 : PortOrder.Rule (edge g174) :=
  PortOrder.labelled g174 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g162 g14) (PortOrder.four_bounds g14 g45 g162 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg162) (by exact @boundg14))
    a12roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g174.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g162 g14) p)) (a12roles e.1) (a12roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g187p5 : Rule (edge g187) :=
  labelled_rule g187 g45 g188 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @boundg45) (by exact @boundg188) (by decide) (by decide)

theorem pruned030184650v6on1 : Universal (PendantPivot.Forward (edge g183) roots030184650v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g183) roots030184650v6o g191 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184650v6on1e0)

theorem pruned030184650v6on2 : Universal (PendantPivot.Forward (edge g183) roots030184650v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g183) roots030184650v6o g192 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184650v6on2e0)

theorem boundg195 : Universal (edge g195) 18 :=
  combine_pieces g195 g101 g186 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg186) (by decide) (by decide)

def g197p0 : Rule (edge g197) :=
  labelled_rule g197 g14 g198 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg198) (by decide) (by decide)

theorem boundg203 : Universal (edge g203) 19 :=
  PortOrder.by_crossing ([g203p1] : List (Rule (edge g203))).get ([a16] : List (PortOrder.Rule (edge g203))).get 19 9 (by decide) (by decide) (by decide)

noncomputable def a17 : PortOrder.Rule (edge g207) :=
  PortOrder.labelled g207 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g14 g22 g208 g14) (PortOrder.four_bounds g14 g22 g208 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg208) (by exact @boundg14))
    a17roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g207.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g208 g14) p)) (a17roles e.1) (a17roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a18 : PortOrder.Rule (edge g209) :=
  PortOrder.labelled g209 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g14 g45 g208 g14) (PortOrder.four_bounds g14 g45 g208 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg208) (by exact @boundg14))
    a18roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g209.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g208 g14) p)) (a18roles e.1) (a18roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a19 : PortOrder.Rule (edge g210) :=
  PortOrder.labelled g210 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g14 g98 g208 g14) (PortOrder.four_bounds g14 g98 g208 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg208) (by exact @boundg14))
    a19roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g210.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g208 g14) p)) (a19roles e.1) (a19roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg212 : Universal (edge g212) 19 :=
  combine_pieces g212 g101 g208 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @boundg101) (by exact @boundg208) (by decide) (by decide)

theorem boundg216 : Universal (edge g216) 10 :=
  LeafCertificates.relabel g216 g101 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg101) (by decide)

noncomputable def a20 : PortOrder.Rule (edge g217) :=
  PortOrder.labelled g217 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g14 g106 g208 g14) (PortOrder.four_bounds g14 g106 g208 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg208) (by exact @boundg14))
    a20roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g217.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g208 g14) p)) (a20roles e.1) (a20roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg219 : Universal (edge g219) 20 :=
  combine_pieces g219 g109 g208 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @boundg109) (by exact @boundg208) (by decide) (by decide)

noncomputable def a21 : PortOrder.Rule (edge g220) :=
  PortOrder.labelled g220 (PortOrder.four 0 7 10 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests g14 g111 g208 g14) (PortOrder.four_bounds g14 g111 g208 g14 (by exact @boundg14) (by exact @boundg111) (by exact @boundg208) (by exact @boundg14))
    a21roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g220.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g111 g208 g14) p)) (a21roles e.1) (a21roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg222 : Universal (edge g222) 21 :=
  combine_pieces g222 g114 g208 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @boundg114) (by exact @boundg208) (by decide) (by decide)

theorem fixed030184658v1on0e0 : Universal (edge g225) 28 :=
  LeafCertificates.relabel g225 g191 ([0, 1, 7, 8, 14, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184650v6on1e0) (by decide)

theorem fixed030184658v1on1e0 : Universal (edge g226) 30 :=
  LeafCertificates.relabel g226 g192 ([0, 1, 7, 8, 14, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184650v6on2e0) (by decide)

theorem fixed030184658v6on0e0 : Universal (edge g229) 28 :=
  LeafCertificates.relabel g229 g191 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184650v6on1e0) (by decide)

theorem fixed030184658v6on1e0 : Universal (edge g230) 30 :=
  LeafCertificates.relabel g230 g192 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184650v6on2e0) (by decide)

theorem boundg244 : Universal (edge g244) 13 :=
  LeafCertificates.relabel g244 g95 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg95) (by decide)

theorem pruned030184668v1on0 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g263 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184668v1on0e0)

def g273p6 : Rule (edge g273) :=
  labelled_rule g273 g14 g274 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg274) (by decide) (by decide)

def g300p6 : Rule (edge g300) :=
  labelled_rule g300 g14 g301 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg301) (by decide) (by decide)

theorem boundg303 : Universal (edge g303) 12 :=
  LeafCertificates.relabel g303 g162 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg162) (by decide)

def g311p0 : Rule (edge g311) :=
  labelled_rule g311 g14 g312 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg312) (by decide) (by decide)

theorem boundg313 : Universal (edge g313) 13 :=
  combine_pieces g313 g101 g314 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @boundg101) (by exact @boundg314) (by decide) (by decide)

theorem boundg318 : Universal (edge g318) 10 :=
  LeafCertificates.relabel g318 g301 ([4, 1, 5, 0, 2, 3, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg301) (by decide)

theorem fixed030184683v6on0e0 : Universal (edge g320) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g320))).get ([a37] : List (PortOrder.Rule (edge g320))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184683v6on1e0 : Universal (edge g321) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g321))).get ([a38] : List (PortOrder.Rule (edge g321))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg324 : Universal (edge g324) 18 :=
  combine_pieces g324 g101 g319 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg319) (by decide) (by decide)

theorem boundg330 : Universal (edge g330) 19 :=
  combine_pieces g330 g109 g319 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @boundg109) (by exact @boundg319) (by decide) (by decide)

theorem boundg356 : Universal (edge g356) 12 :=
  combine_pieces g356 g132 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg132) (by exact @boundg132) (by decide) (by decide)

def g358p2 : Rule (edge g358) :=
  labelled_rule g358 g14 g360 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg360) (by decide) (by decide)

theorem boundg363 : Universal (edge g363) 14 :=
  combine_pieces g363 g132 g139 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg132) (by exact @boundg139) (by decide) (by decide)

theorem boundg380 : Universal (edge g380) 12 :=
  combine_pieces g380 g163 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg163) (by exact @boundg132) (by decide) (by decide)

def g385p1 : Rule (edge g385) :=
  labelled_rule g385 g386 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg386) (by exact @boundg14) (by decide) (by decide)

theorem boundg403 : Universal (edge g403) 11 :=
  combine_pieces g403 g69 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    6 7 (by exact @boundg69) (by exact @boundg132) (by decide) (by decide)

def g418p1 : Rule (edge g418) :=
  labelled_rule g418 g19 g419 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg19) (by exact @boundg419) (by decide) (by decide)

def g421p1 : Rule (edge g421) :=
  labelled_rule g421 g14 g419 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg419) (by decide) (by decide)

theorem boundg422 : Universal (edge g422) 8 :=
  combine_pieces g422 g188 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @boundg188) (by exact @boundg22) (by decide) (by decide)

def g445p6 : Rule (edge g445) :=
  labelled_rule g445 g19 g446 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg19) (by exact @boundg446) (by decide) (by decide)

theorem boundg456 : Universal (edge g456) 9 :=
  LeafCertificates.relabel g456 g161 ([4, 1, 2, 3, 5, 6, 7, 0]).get true (by decide) (by decide) (by exact @boundg161) (by decide)

theorem boundg474 : Universal (edge g474) 9 :=
  LeafCertificates.relabel g474 g172 ([0, 1, 2, 3, 6, 7, 4, 5]).get false (by decide) (by decide) (by exact @boundg172) (by decide)

theorem boundg475 : Universal (edge g475) 12 :=
  combine_pieces g475 g314 g314 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg314) (by exact @boundg314) (by decide) (by decide)

theorem boundg485 : Universal (edge g485) 14 :=
  combine_pieces g485 g163 g169 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg163) (by exact @boundg169) (by decide) (by decide)

def g504p0 : Rule (edge g504) :=
  labelled_rule g504 g503 g505 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 6 (by exact @boundg503) (by exact @boundg505) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg30 : Universal (edge g30) 22 :=
  ScoreSeed.by_scores ([g30p0, g30p1, g30p6] : List (Rule (edge g30))).get 22 8 13 (by decide) (PortOrder.turn_middle (D:=edge g30) (E:=edge g31) (by decide) middle1 (by decide))

theorem fixed329254970v0in1e0 : Universal (edge g41) 28 :=
  by_window ([g41p0, g41p2] : List (Rule (edge g41))).get 28 0 14 (by decide) (by decide)

theorem boundg64 : Universal (edge g64) 24 :=
  ScoreSeed.by_scores ([g64p0, g64p1, g64p7] : List (Rule (edge g64))).get 24 11 13 (by decide) middle3

noncomputable def site028385209v0o : PendantPivot.Record :=
  ⟨"c16-028385209",g70,0,true,3,prunedExtra028385209v0o,fun r t extra h ok => by exact @case028385209v0o r t extra h ok⟩

noncomputable def site029982737v0o : PendantPivot.Record :=
  ⟨"c16-029982737",g78,0,true,3,prunedExtra029982737v0o,fun r t extra h ok => by exact @case029982737v0o r t extra h ok⟩

theorem boundg89 : Universal (edge g89) 20 :=
  by_window ([g89p1, g89p2] : List (Rule (edge g89))).get 20 0 9 (by decide) (by decide)

def g92p4 : Rule (edge g92) :=
  labelled_rule g92 g45 g93 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 13 (by exact @boundg45) (by exact @boundg93) (by decide) (by decide)

theorem pruned030184618v1on1 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g94 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184618v1on1e0)

theorem pruned030184618v1on2 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g96 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184618v1on2e0)

theorem boundg102 : Universal (edge g102) 21 :=
  ScoreSeed.by_scores ([g102p0, g102p1] : List (Rule (edge g102))).get 21 7 10 (by decide) middle4

theorem fixed030184620v1on0e0 : Universal (edge g122) 28 :=
  LeafCertificates.relabel g122 g94 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184618v1on1e0) (by decide)

theorem fixed030184620v1on1e0 : Universal (edge g123) 30 :=
  LeafCertificates.relabel g123 g96 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184618v1on2e0) (by decide)

theorem boundg130 : Universal (edge g130) 17 :=
  ScoreSeed.by_scores ([g130p0, g130p1, g130p2] : List (Rule (edge g130))).get 17 5 8 (by decide) middle5

theorem fixed030184635v1on0e0 : Universal (edge g137) 26 :=
  by_window ([g137p1, g137p9] : List (Rule (edge g137))).get 26 4 0 (by decide) (by decide)

theorem fixed030184635v1on1e0 : Universal (edge g144) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g144))).get ([a8] : List (PortOrder.Rule (edge g144))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184635v1on2e0 : Universal (edge g145) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g145))).get ([a9] : List (PortOrder.Rule (edge g145))).get 30 15 (by decide) (by decide) (by decide)

def g146p1 : Rule (edge g146) :=
  labelled_rule g146 g148 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg148) (by exact @boundg14) (by decide) (by decide)

theorem boundg150 : Universal (edge g150) 20 :=
  ScoreSeed.by_scores ([g150p0, g150p1] : List (Rule (edge g150))).get 20 7 10 (by decide) middle6

theorem boundg166 : Universal (edge g166) 13 :=
  LeafCertificates.relabel g166 g93 ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg93) (by decide)

def g167p9 : Rule (edge g167) :=
  labelled_rule g167 g45 g170 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 12 (by exact @boundg45) (by exact @boundg170) (by decide) (by decide)

theorem pruned030184648v1on1 : Universal (PendantPivot.Forward (edge g159) roots030184648v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g159) roots030184648v1o g173 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184648v1on1e0)

theorem pruned030184648v1on2 : Universal (PendantPivot.Forward (edge g159) roots030184648v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g159) roots030184648v1o g174 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184648v1on2e0)

theorem fixed030184648v6on1e0 : Universal (edge g177) 28 :=
  LeafCertificates.relabel g177 g173 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed030184648v1on1e0) (by decide)

theorem fixed030184648v6on2e0 : Universal (edge g178) 30 :=
  LeafCertificates.relabel g178 g174 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184648v1on2e0) (by decide)

theorem fixed030184650v1on0e0 : Universal (edge g181) 28 :=
  LeafCertificates.relabel g181 g173 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184648v1on1e0) (by decide)

theorem fixed030184650v1on1e0 : Universal (edge g182) 30 :=
  LeafCertificates.relabel g182 g174 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184648v1on2e0) (by decide)

def g184p2 : Rule (edge g184) :=
  labelled_rule g184 g14 g187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg14) (by exact @boundg187) (by decide) (by decide)

theorem boundg190 : Universal (edge g190) 13 :=
  combine_pieces g190 g93 g22 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 3 (by exact @boundg93) (by exact @boundg22) (by decide) (by decide)

theorem boundg199 : Universal (edge g199) 13 :=
  combine_pieces g199 g101 g200 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @boundg101) (by exact @boundg200) (by decide) (by decide)

theorem boundg206 : Universal (edge g206) 13 :=
  combine_pieces g206 g93 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 4 (by exact @boundg93) (by exact @boundg45) (by decide) (by decide)

theorem pruned030184652v6on1 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g207 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184652v6on1e0)

theorem pruned030184652v6on2 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g209 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184652v6on2e0)

def g210p0 : Rule (edge g210) :=
  labelled_rule g210 g14 g211 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg14) (by exact @boundg211) (by decide) (by decide)

def g214p0 : Rule (edge g214) :=
  labelled_rule g214 g14 g215 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg215) (by decide) (by decide)

def g217p0 : Rule (edge g217) :=
  labelled_rule g217 g14 g218 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @boundg14) (by exact @boundg218) (by decide) (by decide)

def g220p0 : Rule (edge g220) :=
  labelled_rule g220 g14 g221 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 19 (by exact @boundg14) (by exact @boundg221) (by decide) (by decide)

theorem fixed030184660v6on0e0 : Universal (edge g234) 28 :=
  LeafCertificates.relabel g234 g207 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184652v6on1e0) (by decide)

theorem fixed030184660v6on1e0 : Universal (edge g235) 30 :=
  LeafCertificates.relabel g235 g209 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184652v6on2e0) (by decide)

def g241p1 : Rule (edge g241) :=
  labelled_rule g241 g14 g242 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg242) (by decide) (by decide)

theorem fixed030184666v1on0e0 : Universal (edge g243) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g243))).get ([a22] : List (PortOrder.Rule (edge g243))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184666v1on1e0 : Universal (edge g245) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g245))).get ([a23] : List (PortOrder.Rule (edge g245))).get 30 15 (by decide) (by decide) (by decide)

def g246p1 : Rule (edge g246) :=
  labelled_rule g246 g248 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg248) (by exact @boundg14) (by decide) (by decide)

def g252p1 : Rule (edge g252) :=
  labelled_rule g252 g254 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg254) (by exact @boundg14) (by decide) (by decide)

def g255p1 : Rule (edge g255) :=
  labelled_rule g255 g257 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @boundg257) (by exact @boundg14) (by decide) (by decide)

def g258p1 : Rule (edge g258) :=
  labelled_rule g258 g260 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @boundg260) (by exact @boundg14) (by decide) (by decide)

def g273p0 : Rule (edge g273) :=
  labelled_rule g273 g275 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg275) (by exact @boundg14) (by decide) (by decide)

noncomputable def a29 : PortOrder.Rule (edge g276) :=
  PortOrder.labelled g276 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g275 g14) (PortOrder.four_bounds g14 g22 g275 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg275) (by exact @boundg14))
    a29roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g276.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g275 g14) p)) (a29roles e.1) (a29roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a30 : PortOrder.Rule (edge g277) :=
  PortOrder.labelled g277 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g275 g14) (PortOrder.four_bounds g14 g45 g275 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg275) (by exact @boundg14))
    a30roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g277.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g275 g14) p)) (a30roles e.1) (a30roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a31 : PortOrder.Rule (edge g278) :=
  PortOrder.labelled g278 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g275 g14) (PortOrder.four_bounds g14 g98 g275 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg275) (by exact @boundg14))
    a31roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g278.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g275 g14) p)) (a31roles e.1) (a31roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg280 : Universal (edge g280) 18 :=
  combine_pieces g280 g101 g275 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg275) (by decide) (by decide)

noncomputable def a32 : PortOrder.Rule (edge g284) :=
  PortOrder.labelled g284 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests g14 g106 g275 g14) (PortOrder.four_bounds g14 g106 g275 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg275) (by exact @boundg14))
    a32roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g284.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g275 g14) p)) (a32roles e.1) (a32roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg286 : Universal (edge g286) 19 :=
  combine_pieces g286 g109 g275 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5, .inl 6]).get
    12 12 (by exact @boundg109) (by exact @boundg275) (by decide) (by decide)

noncomputable def a33 : PortOrder.Rule (edge g294) :=
  PortOrder.labelled g294 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g14 g55 g275 g14) (PortOrder.four_bounds g14 g55 g275 g14 (by exact @boundg14) (by exact @boundg55) (by exact @boundg275) (by exact @boundg14))
    a33roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g294.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g55 g275 g14) p)) (a33roles e.1) (a33roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg300 : Universal (edge g300) 17 :=
  ScoreSeed.by_scores ([g300p6, g300p0] : List (Rule (edge g300))).get 17 5 9 (by decide) middle11

theorem fixed030184681v6on0e0 : Universal (edge g304) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g304))).get ([a34] : List (PortOrder.Rule (edge g304))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184681v6on1e0 : Universal (edge g305) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g305))).get ([a35] : List (PortOrder.Rule (edge g305))).get 30 15 (by decide) (by decide) (by decide)

def g306p1 : Rule (edge g306) :=
  labelled_rule g306 g308 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg308) (by exact @boundg14) (by decide) (by decide)

theorem boundg311 : Universal (edge g311) 19 :=
  ScoreSeed.by_scores ([g311p0, g311p1] : List (Rule (edge g311))).get 19 6 10 (by decide) middle12

theorem boundg317 : Universal (edge g317) 18 :=
  ScoreSeed.by_scores ([g317p6, g317p0] : List (Rule (edge g317))).get 18 6 9 (by decide) middle13

theorem boundg335 : Universal (edge g335) 12 :=
  LeafCertificates.relabel g335 g170 ([0, 1, 2, 3, 4, 7, 8, 5, 6]).get false (by decide) (by decide) (by exact @boundg170) (by decide)

theorem boundg347 : Universal (edge g347) 13 :=
  combine_pieces g347 g348 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg348) (by exact @boundg45) (by decide) (by decide)

theorem pruned030184692v6on1 : Universal (PendantPivot.Forward (edge g345) roots030184692v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g345) roots030184692v6o g349 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184692v6on1e0)

theorem pruned030184692v6on2 : Universal (PendantPivot.Forward (edge g345) roots030184692v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g345) roots030184692v6o g350 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184692v6on2e0)

def g355p2 : Rule (edge g355) :=
  labelled_rule g355 g14 g358 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg358) (by decide) (by decide)

def g362p4 : Rule (edge g362) :=
  labelled_rule g362 g22 g364 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @boundg22) (by exact @boundg364) (by decide) (by decide)

theorem fixed030184698v1on1e0 : Universal (edge g365) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g365))).get ([a41] : List (PortOrder.Rule (edge g365))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184698v1on2e0 : Universal (edge g366) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g366))).get ([a42] : List (PortOrder.Rule (edge g366))).get 30 15 (by decide) (by decide) (by decide)

def g367p1 : Rule (edge g367) :=
  labelled_rule g367 g369 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg369) (by exact @boundg14) (by decide) (by decide)

theorem boundg384 : Universal (edge g384) 12 :=
  LeafCertificates.relabel g384 g348 ([1, 0, 7, 8, 2, 4, 5, 6, 3]).get false (by decide) (by decide) (by exact @boundg348) (by decide)

def g385p4 : Rule (edge g385) :=
  labelled_rule g385 g55 g387 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 12 (by exact @boundg55) (by exact @boundg387) (by decide) (by decide)

theorem fixed030184707v1on1e0 : Universal (edge g388) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g388))).get ([a44] : List (PortOrder.Rule (edge g388))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184707v1on2e0 : Universal (edge g389) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g389))).get ([a45] : List (PortOrder.Rule (edge g389))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg401 : Universal (edge g401) 12 :=
  combine_pieces g401 g200 g132 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @boundg200) (by exact @boundg132) (by decide) (by decide)

theorem boundg402 : Universal (edge g402) 15 :=
  ScoreSeed.by_scores ([g402p1, g402p0, g402p5] : List (Rule (edge g402))).get 15 4 7 (by decide) middle18

def g405p2 : Rule (edge g405) :=
  labelled_rule g405 g19 g406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 12 (by exact @boundg19) (by exact @boundg406) (by decide) (by decide)

def g418p0 : Rule (edge g418) :=
  labelled_rule g418 g420 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg420) (by exact @boundg14) (by decide) (by decide)

theorem boundg421 : Universal (edge g421) 16 :=
  by_window ([g421p1, g421p5] : List (Rule (edge g421))).get 16 0 8 (by decide) (by decide)

noncomputable def a48 : PortOrder.Rule (edge g423) :=
  PortOrder.labelled g423 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g420 g14) (PortOrder.four_bounds g14 g22 g420 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg420) (by exact @boundg14))
    a48roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g423.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g420 g14) p)) (a48roles e.1) (a48roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a49 : PortOrder.Rule (edge g424) :=
  PortOrder.labelled g424 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g420 g14) (PortOrder.four_bounds g14 g45 g420 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg420) (by exact @boundg14))
    a49roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g424.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g420 g14) p)) (a49roles e.1) (a49roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a50 : PortOrder.Rule (edge g425) :=
  PortOrder.labelled g425 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g420 g14) (PortOrder.four_bounds g14 g98 g420 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg420) (by exact @boundg14))
    a50roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g425.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g420 g14) p)) (a50roles e.1) (a50roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg427 : Universal (edge g427) 18 :=
  combine_pieces g427 g101 g420 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg420) (by decide) (by decide)

noncomputable def a51 : PortOrder.Rule (edge g440) :=
  PortOrder.labelled g440 (PortOrder.four 0 2 10 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 12 12 0)
    (PortOrder.forests g14 g55 g420 g14) (PortOrder.four_bounds g14 g55 g420 g14 (by exact @boundg14) (by exact @boundg55) (by exact @boundg420) (by exact @boundg14))
    a51roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g440.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g55 g420 g14) p)) (a51roles e.1) (a51roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g445p0 : Rule (edge g445) :=
  labelled_rule g445 g447 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg447) (by exact @boundg14) (by decide) (by decide)

theorem boundg450 : Universal (edge g450) 7 :=
  LeafCertificates.relabel g450 g200 ([2, 0, 3, 4, 1]).get false (by decide) (by decide) (by exact @boundg200) (by decide)

theorem boundg454 : Universal (edge g454) 14 :=
  by_window ([g454p4, g454p1] : List (Rule (edge g454))).get 14 0 7 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

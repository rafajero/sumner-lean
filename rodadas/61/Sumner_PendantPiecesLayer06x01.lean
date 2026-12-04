import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer05x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385228v2o : PendantPivot.Record :=
  ⟨"c16-028385228",g4,2,true,0,prunedExtra028385228v2o,fun r t extra h ok => by exact @case028385228v2o r t extra h ok⟩

noncomputable def site028385229v2o : PendantPivot.Record :=
  ⟨"c16-028385229",g7,2,true,0,prunedExtra028385229v2o,fun r t extra h ok => by exact @case028385229v2o r t extra h ok⟩

def g13p1 : Rule (edge g13) :=
  labelled_rule g13 g18 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 1 (by exact @boundg18) (by exact @boundg19) (by decide) (by decide)

def g24p1 : Rule (edge g24) :=
  labelled_rule g24 g28 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg28) (by exact @boundg19) (by decide) (by decide)

def g30p1 : Rule (edge g30) :=
  labelled_rule g30 g28 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg28) (by exact @boundg14) (by decide) (by decide)

def g30p6 : Rule (edge g30) :=
  labelled_rule g30 g34 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 0), .inl 11]).get
    14 1 (by exact @boundg34) (by exact @boundg19) (by decide) (by decide)

def g41p2 : Rule (edge g41) :=
  labelled_rule g41 g45 g46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @boundg45) (by exact @boundg46) (by decide) (by decide)

def g51p1 : Rule (edge g51) :=
  labelled_rule g51 g54 g55 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 2 (by exact @boundg54) (by exact @boundg55) (by decide) (by decide)

def g58p1 : Rule (edge g58) :=
  labelled_rule g58 g54 g19 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 1 (by exact @boundg54) (by exact @boundg19) (by decide) (by decide)

def g58p8 : Rule (edge g58) :=
  labelled_rule g58 g61 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9]).get
    14 4 (by exact @boundg61) (by exact @boundg45) (by decide) (by decide)

def g64p1 : Rule (edge g64) :=
  labelled_rule g64 g54 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @boundg54) (by exact @boundg14) (by decide) (by decide)

def g64p7 : Rule (edge g64) :=
  labelled_rule g64 g67 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8]).get
    13 4 (by exact @boundg67) (by exact @boundg45) (by decide) (by decide)

theorem case028385209v0o (r t extra : ℕ) (_margin : 3≤r+2*t+extra) (ok : prunedExtra028385209v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g70) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g70)) (p:=0) (edge g71) roots028385209v0o 1
    ⟨label028385209v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=19) (a:=1+r) (t:=t) (extra:=extra) (edge g71) roots028385209v0o (by exact @boundg71)
    (by omega) (by decide) (fun h => by exact @short028385209v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385209v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case029982737v0o (r t extra : ℕ) (_margin : 3≤r+2*t+extra) (ok : prunedExtra029982737v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g78) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g78)) (p:=0) (edge g79) roots029982737v0o 1
    ⟨label029982737v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=19) (a:=1+r) (t:=t) (extra:=extra) (edge g79) roots029982737v0o (by exact @boundg79)
    (by omega) (by decide) (fun h => by exact @short029982737v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots029982737v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

def g89p2 : Rule (edge g89) :=
  labelled_rule g89 g14 g90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @boundg14) (by exact @boundg90) (by decide) (by decide)

theorem boundg93 : Universal (edge g93) 13 :=
  LeafCertificates.relabel g93 g67 ([0, 1, 7, 8, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg67) (by decide)

theorem fixed030184618v1on1e0 : Universal (edge g94) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g94))).get ([a2] : List (PortOrder.Rule (edge g94))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184618v1on2e0 : Universal (edge g96) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g96))).get ([a3] : List (PortOrder.Rule (edge g96))).get 30 15 (by decide) (by decide) (by decide)

def g97p1 : Rule (edge g97) :=
  labelled_rule g97 g100 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg100) (by exact @boundg14) (by decide) (by decide)

def g102p1 : Rule (edge g102) :=
  labelled_rule g102 g104 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @boundg104) (by exact @boundg14) (by decide) (by decide)

def g105p1 : Rule (edge g105) :=
  labelled_rule g105 g108 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg108) (by exact @boundg14) (by decide) (by decide)

def g110p1 : Rule (edge g110) :=
  labelled_rule g110 g113 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @boundg113) (by exact @boundg14) (by decide) (by decide)

def g115p1 : Rule (edge g115) :=
  labelled_rule g115 g118 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @boundg118) (by exact @boundg14) (by decide) (by decide)

def g130p0 : Rule (edge g130) :=
  labelled_rule g130 g131 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg131) (by exact @boundg14) (by decide) (by decide)

def g137p9 : Rule (edge g137) :=
  labelled_rule g137 g45 g140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 12 (by exact @boundg45) (by exact @boundg140) (by decide) (by decide)

noncomputable def a8 : PortOrder.Rule (edge g144) :=
  PortOrder.labelled g144 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g131 g14) (PortOrder.four_bounds g14 g22 g131 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg131) (by exact @boundg14))
    a8roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g144.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g131 g14) p)) (a8roles e.1) (a8roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a9 : PortOrder.Rule (edge g145) :=
  PortOrder.labelled g145 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g131 g14) (PortOrder.four_bounds g14 g45 g131 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg131) (by exact @boundg14))
    a9roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g145.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g131 g14) p)) (a9roles e.1) (a9roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a10 : PortOrder.Rule (edge g146) :=
  PortOrder.labelled g146 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g131 g14) (PortOrder.four_bounds g14 g98 g131 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg131) (by exact @boundg14))
    a10roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g146.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g131 g14) p)) (a10roles e.1) (a10roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg148 : Universal (edge g148) 18 :=
  combine_pieces g148 g101 g131 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 3, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg131) (by decide) (by decide)

def g150p1 : Rule (edge g150) :=
  labelled_rule g150 g152 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg152) (by exact @boundg14) (by decide) (by decide)

def g164p5 : Rule (edge g164) :=
  labelled_rule g164 g45 g165 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg45) (by exact @boundg165) (by decide) (by decide)

def g167p1 : Rule (edge g167) :=
  labelled_rule g167 g168 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg168) (by exact @boundg14) (by decide) (by decide)

theorem boundg170 : Universal (edge g170) 12 :=
  by_window ([g170p4, g170p0] : List (Rule (edge g170))).get 12 0 6 (by decide) (by decide)

theorem fixed030184648v1on1e0 : Universal (edge g173) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g173))).get ([a11] : List (PortOrder.Rule (edge g173))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184648v1on2e0 : Universal (edge g174) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g174))).get ([a12] : List (PortOrder.Rule (edge g174))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg187 : Universal (edge g187) 16 :=
  by_window ([g187p1, g187p5] : List (Rule (edge g187))).get 16 0 8 (by decide) (by decide)

def g193p1 : Rule (edge g193) :=
  labelled_rule g193 g195 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg195) (by exact @boundg14) (by decide) (by decide)

theorem boundg200 : Universal (edge g200) 7 :=
  LeafCertificates.relabel g200 g165 ([1, 2, 0, 3, 4]).get false (by decide) (by decide) (by exact @boundg165) (by decide)

theorem boundg202 : Universal (edge g202) 19 :=
  combine_pieces g202 g203 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 2 (by exact @boundg203) (by exact @boundg55) (by decide) (by decide)

theorem fixed030184652v6on1e0 : Universal (edge g207) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g207))).get ([a17] : List (PortOrder.Rule (edge g207))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184652v6on2e0 : Universal (edge g209) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g209))).get ([a18] : List (PortOrder.Rule (edge g209))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg211 : Universal (edge g211) 19 :=
  combine_pieces g211 g203 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    19 5 (by exact @boundg203) (by exact @boundg98) (by decide) (by decide)

def g210p1 : Rule (edge g210) :=
  labelled_rule g210 g212 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @boundg212) (by exact @boundg14) (by decide) (by decide)

theorem boundg215 : Universal (edge g215) 11 :=
  combine_pieces g215 g216 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 5 (by exact @boundg216) (by exact @boundg98) (by decide) (by decide)

theorem boundg218 : Universal (edge g218) 19 :=
  combine_pieces g218 g203 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5]).get
    19 6 (by exact @boundg203) (by exact @boundg106) (by decide) (by decide)

def g217p1 : Rule (edge g217) :=
  labelled_rule g217 g219 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @boundg219) (by exact @boundg14) (by decide) (by decide)

theorem boundg221 : Universal (edge g221) 19 :=
  combine_pieces g221 g203 g111 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    19 7 (by exact @boundg203) (by exact @boundg111) (by decide) (by decide)

def g220p1 : Rule (edge g220) :=
  labelled_rule g220 g222 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @boundg222) (by exact @boundg14) (by decide) (by decide)

theorem pruned030184658v1on0 : Universal (PendantPivot.Forward (edge g224) roots030184658v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g224) roots030184658v1o g225 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184658v1on0e0)

theorem pruned030184658v1on1 : Universal (PendantPivot.Forward (edge g224) roots030184658v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g224) roots030184658v1o g226 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184658v1on1e0)

theorem pruned030184658v6on0 : Universal (PendantPivot.Forward (edge g228) roots030184658v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g228) roots030184658v6o g229 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184658v6on0e0)

theorem pruned030184658v6on1 : Universal (PendantPivot.Forward (edge g228) roots030184658v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g228) roots030184658v6o g230 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184658v6on1e0)

theorem boundg233 : Universal (edge g233) 19 :=
  combine_pieces g233 g203 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 3 (by exact @boundg203) (by exact @boundg22) (by decide) (by decide)

theorem boundg242 : Universal (edge g242) 10 :=
  combine_pieces g242 g216 g45 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @boundg216) (by exact @boundg45) (by decide) (by decide)

noncomputable def a22 : PortOrder.Rule (edge g243) :=
  PortOrder.labelled g243 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests g14 g22 g244 g14) (PortOrder.four_bounds g14 g22 g244 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg244) (by exact @boundg14))
    a22roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g243.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g244 g14) p)) (a22roles e.1) (a22roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a23 : PortOrder.Rule (edge g245) :=
  PortOrder.labelled g245 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests g14 g45 g244 g14) (PortOrder.four_bounds g14 g45 g244 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg244) (by exact @boundg14))
    a23roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g245.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g244 g14) p)) (a23roles e.1) (a23roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a24 : PortOrder.Rule (edge g246) :=
  PortOrder.labelled g246 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests g14 g98 g244 g14) (PortOrder.four_bounds g14 g98 g244 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg244) (by exact @boundg14))
    a24roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g246.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g244 g14) p)) (a24roles e.1) (a24roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg248 : Universal (edge g248) 19 :=
  combine_pieces g248 g101 g244 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 13 (by exact @boundg101) (by exact @boundg244) (by decide) (by decide)

noncomputable def a25 : PortOrder.Rule (edge g252) :=
  PortOrder.labelled g252 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests g14 g106 g244 g14) (PortOrder.four_bounds g14 g106 g244 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg244) (by exact @boundg14))
    a25roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g252.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g244 g14) p)) (a25roles e.1) (a25roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg254 : Universal (edge g254) 20 :=
  combine_pieces g254 g109 g244 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @boundg109) (by exact @boundg244) (by decide) (by decide)

noncomputable def a26 : PortOrder.Rule (edge g255) :=
  PortOrder.labelled g255 (PortOrder.four 0 7 10 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests g14 g111 g244 g14) (PortOrder.four_bounds g14 g111 g244 g14 (by exact @boundg14) (by exact @boundg111) (by exact @boundg244) (by exact @boundg14))
    a26roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g255.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g111 g244 g14) p)) (a26roles e.1) (a26roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg257 : Universal (edge g257) 21 :=
  combine_pieces g257 g114 g244 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @boundg114) (by exact @boundg244) (by decide) (by decide)

noncomputable def a27 : PortOrder.Rule (edge g258) :=
  PortOrder.labelled g258 (PortOrder.four 0 8 10 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests g14 g116 g244 g14) (PortOrder.four_bounds g14 g116 g244 g14 (by exact @boundg14) (by exact @boundg116) (by exact @boundg244) (by exact @boundg14))
    a27roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g258.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g116 g244 g14) p)) (a27roles e.1) (a27roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg260 : Universal (edge g260) 22 :=
  combine_pieces g260 g119 g244 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @boundg119) (by exact @boundg244) (by decide) (by decide)

theorem boundg275 : Universal (edge g275) 12 :=
  LeafCertificates.relabel g275 g131 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @boundg131) (by decide)

def g300p0 : Rule (edge g300) :=
  labelled_rule g300 g303 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg303) (by exact @boundg14) (by decide) (by decide)

noncomputable def a34 : PortOrder.Rule (edge g304) :=
  PortOrder.labelled g304 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g303 g14) (PortOrder.four_bounds g14 g22 g303 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg303) (by exact @boundg14))
    a34roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g304.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g303 g14) p)) (a34roles e.1) (a34roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a35 : PortOrder.Rule (edge g305) :=
  PortOrder.labelled g305 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g303 g14) (PortOrder.four_bounds g14 g45 g303 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg303) (by exact @boundg14))
    a35roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g305.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g303 g14) p)) (a35roles e.1) (a35roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a36 : PortOrder.Rule (edge g306) :=
  PortOrder.labelled g306 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g303 g14) (PortOrder.four_bounds g14 g98 g303 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg303) (by exact @boundg14))
    a36roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g306.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g303 g14) p)) (a36roles e.1) (a36roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem boundg308 : Universal (edge g308) 18 :=
  combine_pieces g308 g101 g303 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    10 12 (by exact @boundg101) (by exact @boundg303) (by decide) (by decide)

def g311p1 : Rule (edge g311) :=
  labelled_rule g311 g313 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg313) (by exact @boundg14) (by decide) (by decide)

def g317p6 : Rule (edge g317) :=
  labelled_rule g317 g14 g318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg318) (by decide) (by decide)

theorem pruned030184683v6on0 : Universal (PendantPivot.Forward (edge g316) roots030184683v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g316) roots030184683v6o g320 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184683v6on0e0)

theorem pruned030184683v6on1 : Universal (PendantPivot.Forward (edge g316) roots030184683v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g316) roots030184683v6o g321 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184683v6on1e0)

def g322p1 : Rule (edge g322) :=
  labelled_rule g322 g324 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg324) (by exact @boundg14) (by decide) (by decide)

def g328p1 : Rule (edge g328) :=
  labelled_rule g328 g330 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg330) (by exact @boundg14) (by decide) (by decide)

theorem boundg348 : Universal (edge g348) 12 :=
  LeafCertificates.relabel g348 g140 ([0, 1, 4, 8, 5, 6, 7, 2, 3]).get false (by decide) (by decide) (by exact @boundg140) (by decide)

theorem fixed030184692v6on1e0 : Universal (edge g349) 28 :=
  LeafCertificates.relabel g349 g320 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9]).get false (by decide) (by decide) (by exact @fixed030184683v6on0e0) (by decide)

theorem fixed030184692v6on2e0 : Universal (edge g350) 30 :=
  LeafCertificates.relabel g350 g321 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184683v6on1e0) (by decide)

def g355p0 : Rule (edge g355) :=
  labelled_rule g355 g356 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg356) (by exact @boundg14) (by decide) (by decide)

theorem boundg358 : Universal (edge g358) 14 :=
  by_window ([g358p5, g358p2, g358p1] : List (Rule (edge g358))).get 14 0 7 (by decide) (by decide)

def g362p1 : Rule (edge g362) :=
  labelled_rule g362 g363 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg363) (by exact @boundg14) (by decide) (by decide)

theorem boundg364 : Universal (edge g364) 12 :=
  combine_pieces g364 g140 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 1 (by exact @boundg140) (by exact @boundg19) (by decide) (by decide)

noncomputable def a41 : PortOrder.Rule (edge g365) :=
  PortOrder.labelled g365 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g356 g14) (PortOrder.four_bounds g14 g22 g356 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg356) (by exact @boundg14))
    a41roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g365.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g356 g14) p)) (a41roles e.1) (a41roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a42 : PortOrder.Rule (edge g366) :=
  PortOrder.labelled g366 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g356 g14) (PortOrder.four_bounds g14 g45 g356 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg356) (by exact @boundg14))
    a42roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g366.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g356 g14) p)) (a42roles e.1) (a42roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

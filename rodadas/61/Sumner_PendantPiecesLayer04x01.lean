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
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385220v2o : PendantPivot.Record :=
  ⟨"c16-028385220",g0,2,true,0,prunedExtra028385220v2o,fun r t extra h ok => by exact @case028385220v2o r t extra h ok⟩

noncomputable def site028385221v2o : PendantPivot.Record :=
  ⟨"c16-028385221",g2,2,true,0,prunedExtra028385221v2o,fun r t extra h ok => by exact @case028385221v2o r t extra h ok⟩

theorem short028385228v2o (j ext : ℕ) (h : 13+j<14) (ok : prunedExtra028385228v2o j≤ext) :
    Universal (PendantPivot.Forward (edge g5) roots028385228v2o j) (2*(13+j)+ext) := by
  have cases : j=0 := by omega
  rcases cases with rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385228v2on0 R ht (by omega)

theorem short028385229v2o (j ext : ℕ) (h : 13+j<14) (ok : prunedExtra028385229v2o j≤ext) :
    Universal (PendantPivot.Forward (edge g8) roots028385229v2o j) (2*(13+j)+ext) := by
  have cases : j=0 := by omega
  rcases cases with rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385229v2on0 R ht (by omega)

theorem pruned028385236v0on0 : Universal (PendantPivot.Forward (edge g11) roots028385236v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g11) roots028385236v0o g12 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed028385236v0on0e0)

def g13p0 : Rule (edge g13) :=
  labelled_rule g13 g14 g15 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg14) (by exact @boundg15) (by decide) (by decide)

theorem boundg20 : Universal (edge g20) 12 :=
  by_window ([g20p2, g20p0] : List (Rule (edge g20))).get 12 0 5 (by decide) (by decide)

def g24p0 : Rule (edge g24) :=
  labelled_rule g24 g14 g26 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg14) (by exact @boundg26) (by decide) (by decide)

theorem boundg32 : Universal (edge g32) 14 :=
  combine_pieces g32 g33 g17 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg33) (by exact @boundg17) (by decide) (by decide)

theorem boundg35 : Universal (edge g35) 10 :=
  by_window ([g35p0, g35p2] : List (Rule (edge g35))).get 10 0 4 (by decide) (by decide)

def g41p0 : Rule (edge g41) :=
  labelled_rule g41 g14 g42 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg14) (by exact @boundg42) (by decide) (by decide)

def g46p0 : Rule (edge g46) :=
  labelled_rule g46 g14 g47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg47) (by decide) (by decide)

def g51p0 : Rule (edge g51) :=
  labelled_rule g51 g14 g52 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg14) (by exact @boundg52) (by decide) (by decide)

theorem boundg56 : Universal (edge g56) 12 :=
  by_window ([g56p0, g56p1] : List (Rule (edge g56))).get 12 0 4 (by decide) (by decide)

def g58p0 : Rule (edge g58) :=
  labelled_rule g58 g14 g59 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg14) (by exact @boundg59) (by decide) (by decide)

def g61p0 : Rule (edge g61) :=
  labelled_rule g61 g14 g62 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @boundg14) (by exact @boundg62) (by decide) (by decide)

def g64p0 : Rule (edge g64) :=
  labelled_rule g64 g14 g65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg14) (by exact @boundg65) (by decide) (by decide)

def g67p0 : Rule (edge g67) :=
  labelled_rule g67 g14 g68 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg68) (by decide) (by decide)

def g67p2 : Rule (edge g67) :=
  labelled_rule g67 g45 g69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 6 (by exact @boundg45) (by exact @boundg69) (by decide) (by decide)

noncomputable def a1 : PortOrder.Rule (edge g51) :=
  PortOrder.labelled g51 (PortOrder.four 0 7 5 2) (PortOrder.four 0 8 8 2) (PortOrder.four 0 13 8 14)
    (PortOrder.forests g14 g53 g57 g55) (PortOrder.four_bounds g14 g53 g57 g55 (by exact @boundg14) (by exact @boundg53) (by exact @boundg57) (by exact @boundg55))
    a1roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g51.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g53 g57 g55) p)) (a1roles e.1) (a1roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem pruned028385209v0on0 : Universal (PendantPivot.Forward (edge g71) roots028385209v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g71) roots028385209v0o g73 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed028385209v0on0e0)

theorem pruned028385209v0on1 : Universal (PendantPivot.Forward (edge g71) roots028385209v0o 1) 30 :=
  PendantPivot.pruned_certificate (edge g71) roots028385209v0o g74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed028385209v0on1e0)

theorem pruned028385209v0on2 : Universal (PendantPivot.Forward (edge g71) roots028385209v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g71) roots028385209v0o g75 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed028385209v0on2e0)

theorem pruned028385209v0on3 : Universal (PendantPivot.Forward (edge g71) roots028385209v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g71) roots028385209v0o g76 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed028385209v0on3e0)

theorem pruned028385209v0on4 : Universal (PendantPivot.Forward (edge g71) roots028385209v0o 4) 36 :=
  PendantPivot.pruned_certificate (edge g71) roots028385209v0o g77 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed028385209v0on4e0)

theorem boundg80 : Universal (edge g80) 12 :=
  by_window ([g80p0] : List (Rule (edge g80))).get 12 0 6 (by decide) (by decide)

theorem pruned029982737v0on0 : Universal (PendantPivot.Forward (edge g79) roots029982737v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g79) roots029982737v0o g82 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed029982737v0on0e0)

theorem pruned029982737v0on1 : Universal (PendantPivot.Forward (edge g79) roots029982737v0o 1) 30 :=
  PendantPivot.pruned_certificate (edge g79) roots029982737v0o g83 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed029982737v0on1e0)

theorem pruned029982737v0on2 : Universal (PendantPivot.Forward (edge g79) roots029982737v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g79) roots029982737v0o g84 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed029982737v0on2e0)

theorem pruned029982737v0on3 : Universal (PendantPivot.Forward (edge g79) roots029982737v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g79) roots029982737v0o g85 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed029982737v0on3e0)

theorem pruned029982737v0on4 : Universal (PendantPivot.Forward (edge g79) roots029982737v0o 4) 36 :=
  PendantPivot.pruned_certificate (edge g79) roots029982737v0o g86 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed029982737v0on4e0)

def g90p5 : Rule (edge g90) :=
  labelled_rule g90 g45 g33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 7 (by exact @boundg45) (by exact @boundg33) (by decide) (by decide)

theorem boundg95 : Universal (edge g95) 13 :=
  combine_pieces g95 g57 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg57) (by exact @boundg57) (by decide) (by decide)

theorem boundg101 : Universal (edge g101) 10 :=
  by_window ([g101p0] : List (Rule (edge g101))).get 10 0 5 (by decide) (by decide)

def g102p0 : Rule (edge g102) :=
  labelled_rule g102 g14 g103 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg103) (by decide) (by decide)

theorem boundg109 : Universal (edge g109) 12 :=
  by_window ([g109p0] : List (Rule (edge g109))).get 12 0 6 (by decide) (by decide)

theorem boundg119 : Universal (edge g119) 16 :=
  by_window ([g119p0] : List (Rule (edge g119))).get 16 0 8 (by decide) (by decide)

theorem boundg132 : Universal (edge g132) 7 :=
  LeafCertificates.relabel g132 g33 ([1, 2, 3, 4, 0]).get false (by decide) (by decide) (by exact @boundg33) (by decide)

theorem boundg134 : Universal (edge g134) 14 :=
  by_window ([g134p1, g134p5, g134p6] : List (Rule (edge g134))).get 14 0 7 (by decide) (by decide)

theorem boundg138 : Universal (edge g138) 14 :=
  combine_pieces g138 g57 g139 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @boundg57) (by exact @boundg139) (by decide) (by decide)

def g140p0 : Rule (edge g140) :=
  labelled_rule g140 g14 g141 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg14) (by exact @boundg141) (by decide) (by decide)

def g150p0 : Rule (edge g150) :=
  labelled_rule g150 g14 g151 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg151) (by decide) (by decide)

theorem boundg161 : Universal (edge g161) 9 :=
  LeafCertificates.relabel g161 g68 ([0, 6, 7, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @boundg68) (by decide)

theorem boundg162 : Universal (edge g162) 12 :=
  combine_pieces g162 g57 g163 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @boundg57) (by exact @boundg163) (by decide) (by decide)

theorem boundg169 : Universal (edge g169) 9 :=
  combine_pieces g169 g163 g37 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @boundg163) (by exact @boundg37) (by decide) (by decide)

theorem boundg171 : Universal (edge g171) 6 :=
  combine_pieces g171 g69 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1]).get
    6 2 (by exact @boundg69) (by exact @boundg55) (by decide) (by decide)

theorem boundg172 : Universal (edge g172) 9 :=
  LeafCertificates.relabel g172 g141 ([4, 1, 2, 3, 0, 7, 5, 6]).get true (by decide) (by decide) (by exact @boundg141) (by decide)

def g184p1 : Rule (edge g184) :=
  labelled_rule g184 g19 g185 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg19) (by exact @boundg185) (by decide) (by decide)

def g187p1 : Rule (edge g187) :=
  labelled_rule g187 g14 g185 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg185) (by decide) (by decide)

theorem boundg188 : Universal (edge g188) 8 :=
  LeafCertificates.relabel g188 g57 ([1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg57) (by decide)

theorem fixed030184650v6on1e0 : Universal (edge g191) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g191))).get ([a13] : List (PortOrder.Rule (edge g191))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184650v6on2e0 : Universal (edge g192) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g192))).get ([a14] : List (PortOrder.Rule (edge g192))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg198 : Universal (edge g198) 11 :=
  LeafCertificates.relabel g198 g103 ([4, 3, 0, 5, 6, 7, 1, 2, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg103) (by decide)

def g203p1 : Rule (edge g203) :=
  labelled_rule g203 g14 g204 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg204) (by decide) (by decide)

theorem boundg208 : Universal (edge g208) 13 :=
  combine_pieces g208 g48 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 8 (by exact @boundg48) (by exact @boundg57) (by decide) (by decide)

theorem fixed030184668v1on0e0 : Universal (edge g263) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g263))).get ([a28] : List (PortOrder.Rule (edge g263))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg274 : Universal (edge g274) 10 :=
  LeafCertificates.relabel g274 g204 ([6, 5, 7, 8, 9, 0, 1, 2, 3, 4]).get true (by decide) (by decide) (by exact @boundg204) (by decide)

theorem boundg301 : Universal (edge g301) 10 :=
  combine_pieces g301 g302 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @boundg302) (by exact @boundg45) (by decide) (by decide)

theorem boundg312 : Universal (edge g312) 11 :=
  LeafCertificates.relabel g312 g151 ([4, 3, 5, 6, 0, 7, 1, 2, 8, 9, 10]).get true (by decide) (by decide) (by exact @boundg151) (by decide)

theorem boundg314 : Universal (edge g314) 7 :=
  LeafCertificates.relabel g314 g163 ([0, 3, 4, 1, 2]).get false (by decide) (by decide) (by exact @boundg163) (by decide)

def g317p0 : Rule (edge g317) :=
  labelled_rule g317 g319 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg319) (by exact @boundg14) (by decide) (by decide)

noncomputable def a37 : PortOrder.Rule (edge g320) :=
  PortOrder.labelled g320 (PortOrder.four 0 3 10 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests g14 g22 g319 g14) (PortOrder.four_bounds g14 g22 g319 g14 (by exact @boundg14) (by exact @boundg22) (by exact @boundg319) (by exact @boundg14))
    a37roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g320.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g22 g319 g14) p)) (a37roles e.1) (a37roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a38 : PortOrder.Rule (edge g321) :=
  PortOrder.labelled g321 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests g14 g45 g319 g14) (PortOrder.four_bounds g14 g45 g319 g14 (by exact @boundg14) (by exact @boundg45) (by exact @boundg319) (by exact @boundg14))
    a38roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g321.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g45 g319 g14) p)) (a38roles e.1) (a38roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a39 : PortOrder.Rule (edge g322) :=
  PortOrder.labelled g322 (PortOrder.four 0 5 10 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests g14 g98 g319 g14) (PortOrder.four_bounds g14 g98 g319 g14 (by exact @boundg14) (by exact @boundg98) (by exact @boundg319) (by exact @boundg14))
    a39roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g322.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g98 g319 g14) p)) (a39roles e.1) (a39roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def a40 : PortOrder.Rule (edge g328) :=
  PortOrder.labelled g328 (PortOrder.four 0 6 10 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests g14 g106 g319 g14) (PortOrder.four_bounds g14 g106 g319 g14 (by exact @boundg14) (by exact @boundg106) (by exact @boundg319) (by exact @boundg14))
    a40roles (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show g328.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests g14 g106 g319 g14) p)) (a40roles e.1) (a40roles e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def g358p5 : Rule (edge g358) :=
  labelled_rule g358 g22 g359 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 7 (by exact @boundg22) (by exact @boundg359) (by decide) (by decide)

theorem boundg360 : Universal (edge g360) 12 :=
  by_window ([g360p4, g360p1] : List (Rule (edge g360))).get 12 1 5 (by decide) (by decide)

def g379p1 : Rule (edge g379) :=
  labelled_rule g379 g55 g141 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 9 (by exact @boundg55) (by exact @boundg141) (by decide) (by decide)

def g381p1 : Rule (edge g381) :=
  labelled_rule g381 g19 g141 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @boundg19) (by exact @boundg141) (by decide) (by decide)

def g381p5 : Rule (edge g381) :=
  labelled_rule g381 g22 g383 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 7 (by exact @boundg22) (by exact @boundg383) (by decide) (by decide)

theorem boundg386 : Universal (edge g386) 14 :=
  combine_pieces g386 g163 g139 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    7 9 (by exact @boundg163) (by exact @boundg139) (by decide) (by decide)

def g399p1 : Rule (edge g399) :=
  labelled_rule g399 g19 g400 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @boundg19) (by exact @boundg400) (by decide) (by decide)

def g402p1 : Rule (edge g402) :=
  labelled_rule g402 g14 g400 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @boundg14) (by exact @boundg400) (by decide) (by decide)

def g402p5 : Rule (edge g402) :=
  labelled_rule g402 g22 g404 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 8 (by exact @boundg22) (by exact @boundg404) (by decide) (by decide)

theorem boundg419 : Universal (edge g419) 9 :=
  LeafCertificates.relabel g419 g185 ([5, 1, 2, 3, 4, 6, 7, 8, 0]).get true (by decide) (by decide) (by exact @boundg185) (by decide)

theorem boundg446 : Universal (edge g446) 9 :=
  LeafCertificates.relabel g446 g400 ([5, 4, 6, 7, 0, 8, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg400) (by decide)

def g499p2 : Rule (edge g499) :=
  labelled_rule g499 g55 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 8 (by exact @boundg55) (by exact @boundg500) (by decide) (by decide)

def g502p2 : Rule (edge g502) :=
  labelled_rule g502 g19 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @boundg19) (by exact @boundg500) (by decide) (by decide)

def g504p2 : Rule (edge g504) :=
  labelled_rule g504 g14 g500 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @boundg14) (by exact @boundg500) (by decide) (by decide)

theorem boundg505 : Universal (edge g505) 6 :=
  LeafCertificates.relabel g505 g69 ([1, 0, 2, 3]).get false (by decide) (by decide) (by exact @boundg69) (by decide)

theorem boundg522 : Universal (edge g522) 10 :=
  by_window ([g522p2, g522p3] : List (Rule (edge g522))).get 10 0 4 (by decide) (by decide)

def g532p2 : Rule (edge g532) :=
  labelled_rule g532 g14 g533 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @boundg14) (by exact @boundg533) (by decide) (by decide)

theorem boundg543 : Universal (edge g543) 5 :=
  LeafCertificates.relabel g543 g503 ([0, 1, 2, 3]).get true (by decide) (by decide) (by exact @boundg503) (by decide)

def g546p0 : Rule (edge g546) :=
  labelled_rule g546 g14 g547 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @boundg14) (by exact @boundg547) (by decide) (by decide)

theorem boundg557 : Universal (edge g557) 16 :=
  combine_pieces g557 g558 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    11 8 (by exact @boundg558) (by exact @boundg57) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

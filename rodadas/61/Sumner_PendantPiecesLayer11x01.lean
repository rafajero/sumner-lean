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
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer08x03
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed028385236v0on1e0 : Universal (edge g13) 30 :=
  PortOrder.by_crossing ([g13p0, g13p1, g13p3] : List (Rule (edge g13))).get ([a0] : List (PortOrder.Rule (edge g13))).get 30 15 (by decide) (by decide) (by decide)

theorem fixed329254970v0in2e0 : Universal (edge g51) 30 :=
  PortOrder.by_crossing ([g51p0, g51p1, g51p7] : List (Rule (edge g51))).get ([a1] : List (PortOrder.Rule (edge g51))).get 30 15 (by decide) (by decide) (by decide)

theorem pruned030184618v1on0 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g92 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184618v1on0e0)

theorem pruned030184618v1on3 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g97 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184618v1on3e0)

theorem pruned030184618v1on4 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 4) 34 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g105 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184618v1on4e0)

theorem pruned030184618v1on5 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 5) 36 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g110 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184618v1on5e0)

theorem pruned030184618v1on6 : Universal (PendantPivot.Forward (edge g88) roots030184618v1o 6) 38 :=
  PendantPivot.pruned_certificate (edge g88) roots030184618v1o g115 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17, 18, 19]).get) (by decide) (by decide) (by exact @fixed030184618v1on6e0)

theorem fixed030184620v1on2e0 : Universal (edge g124) 32 :=
  LeafCertificates.relabel g124 g97 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184618v1on3e0) (by decide)

theorem fixed030184620v1on3e0 : Universal (edge g125) 34 :=
  LeafCertificates.relabel g125 g105 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184618v1on4e0) (by decide)

theorem fixed030184620v1on4e0 : Universal (edge g126) 36 :=
  LeafCertificates.relabel g126 g110 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @fixed030184618v1on5e0) (by decide)

theorem fixed030184620v1on5e0 : Universal (edge g127) 38 :=
  LeafCertificates.relabel g127 g115 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19]).get false (by decide) (by decide) (by exact @fixed030184618v1on6e0) (by decide)

theorem pruned030184635v1on3 : Universal (PendantPivot.Forward (edge g129) roots030184635v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g129) roots030184635v1o g146 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184635v1on3e0)

theorem fixed030184637v1on2e0 : Universal (edge g157) 32 :=
  LeafCertificates.relabel g157 g146 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184635v1on3e0) (by decide)

theorem boundg160 : Universal (edge g160) 16 :=
  ScoreSeed.by_scores ([g160p1, g160p0, g160p2] : List (Rule (edge g160))).get 16 4 8 (by decide) middle7

theorem short030184648v6o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184648v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g175) roots030184648v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v6on2 R ht (by omega)

theorem fixed030184650v6on0e0 : Universal (edge g189) 26 :=
  by_window ([g189p2, g189p0] : List (Rule (edge g189))).get 26 0 13 (by decide) (by decide)

theorem fixed030184650v6on3e0 : Universal (edge g193) 32 :=
  PortOrder.by_crossing ([g193p0, g193p1, g193p2, g193p9] : List (Rule (edge g193))).get ([a15] : List (PortOrder.Rule (edge g193))).get 32 16 (by decide) (by decide) (by decide)

theorem pruned030184652v6on3 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 3) 32 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g210 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184652v6on3e0)

theorem fixed030184660v6on2e0 : Universal (edge g236) 32 :=
  LeafCertificates.relabel g236 g210 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184652v6on3e0) (by decide)

def g246p5 : Rule (edge g246) :=
  labelled_rule g246 g14 g249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg14) (by exact @boundg249) (by decide) (by decide)

theorem boundg251 : Universal (edge g251) 22 :=
  LeafCertificates.relabel g251 g249 ([0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 5, 6, 7, 8, 14, 15]).get false (by decide) (by decide) (by exact @boundg249) (by decide)

theorem fixed030184666v1on3e0 : Universal (edge g252) 34 :=
  PortOrder.by_crossing ([g252p0, g252p1] : List (Rule (edge g252))).get ([a25] : List (PortOrder.Rule (edge g252))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed030184666v1on4e0 : Universal (edge g255) 36 :=
  PortOrder.by_crossing ([g255p0, g255p1] : List (Rule (edge g255))).get ([a26] : List (PortOrder.Rule (edge g255))).get 36 18 (by decide) (by decide) (by decide)

theorem fixed030184666v1on5e0 : Universal (edge g258) 38 :=
  PortOrder.by_crossing ([g258p0, g258p1] : List (Rule (edge g258))).get ([a27] : List (PortOrder.Rule (edge g258))).get 38 19 (by decide) (by decide) (by decide)

def g278p5 : Rule (edge g278) :=
  labelled_rule g278 g19 g281 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 22 (by exact @boundg19) (by exact @boundg281) (by decide) (by decide)

theorem boundg282 : Universal (edge g282) 20 :=
  combine_pieces g282 g283 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10, .inl 11]).get
    20 4 (by exact @boundg283) (by exact @boundg45) (by decide) (by decide)

theorem fixed030184679v1on3e0 : Universal (edge g284) 34 :=
  PortOrder.by_crossing ([g284p0, g284p1] : List (Rule (edge g284))).get ([a32] : List (PortOrder.Rule (edge g284))).get 34 17 (by decide) (by decide) (by decide)

def g306p2 : Rule (edge g306) :=
  labelled_rule g306 g55 g309 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 22 (by exact @boundg55) (by exact @boundg309) (by decide) (by decide)

def g322p2 : Rule (edge g322) :=
  labelled_rule g322 g22 g325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 22 (by exact @boundg22) (by exact @boundg325) (by decide) (by decide)

theorem pruned030184683v6on3 : Universal (PendantPivot.Forward (edge g316) roots030184683v6o 3) 34 :=
  PendantPivot.pruned_certificate (edge g316) roots030184683v6o g328 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184683v6on3e0)

theorem pruned030184690v1on0 : Universal (PendantPivot.Forward (edge g332) roots030184690v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g332) roots030184690v1o g333 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184690v1on0e0)

theorem fixed030184690v6on0e0 : Universal (edge g340) 26 :=
  LeafCertificates.relabel g340 g333 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184690v1on0e0) (by decide)

theorem fixed030184692v6on4e0 : Universal (edge g352) 34 :=
  LeafCertificates.relabel g352 g328 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184683v6on3e0) (by decide)

theorem fixed030184698v1on3e0 : Universal (edge g367) 32 :=
  PortOrder.by_crossing ([g367p0, g367p1, g367p4, g367p9] : List (Rule (edge g367))).get ([a43] : List (PortOrder.Rule (edge g367))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg379 : Universal (edge g379) 16 :=
  ScoreSeed.by_scores ([g379p1, g379p0, g379p2] : List (Rule (edge g379))).get 16 4 8 (by decide) middle15

theorem short030184707v6o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184707v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g390) roots030184707v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v6on2 R ht (by omega)

theorem short030184709v6o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184709v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g398) roots030184709v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184709v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184709v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184709v6on2 R ht (by omega)

theorem pruned030184713v1on0 : Universal (PendantPivot.Forward (edge g410) roots030184713v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g410) roots030184713v1o g411 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184713v1on0e0)

theorem pruned030184713v1on1 : Universal (PendantPivot.Forward (edge g410) roots030184713v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g410) roots030184713v1o g412 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184713v1on1e0)

theorem boundg413 : Universal (edge g413) 16 :=
  LeafCertificates.relabel g413 g410 ([0, 4, 5, 6, 7, 8, 1, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg410) (by decide)

theorem pruned030184713v6on0 : Universal (PendantPivot.Forward (edge g413) roots030184713v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g413) roots030184713v6o g414 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184713v6on0e0)

theorem pruned030184713v6on1 : Universal (PendantPivot.Forward (edge g413) roots030184713v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g413) roots030184713v6o g415 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184713v6on1e0)

def g425p0 : Rule (edge g425) :=
  labelled_rule g425 g14 g426 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg14) (by exact @boundg426) (by decide) (by decide)

theorem boundg428 : Universal (edge g428) 20 :=
  combine_pieces g428 g283 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @boundg283) (by exact @boundg22) (by decide) (by decide)

theorem boundg430 : Universal (edge g430) 17 :=
  LeafCertificates.relabel g430 g417 ([0, 4, 5, 6, 7, 8, 1, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg417) (by decide)

theorem boundg448 : Universal (edge g448) 15 :=
  ScoreSeed.by_scores ([g448p5, g448p0, g448p4] : List (Rule (edge g448))).get 15 5 7 (by decide) middle21

theorem short030184716v11o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184716v11o j≤ext) :
    Universal (PendantPivot.Forward (edge g459) roots030184716v11o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v11on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v11on1 R ht (by omega)

theorem pruned030184721v1on0 : Universal (PendantPivot.Forward (edge g463) roots030184721v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g463) roots030184721v1o g464 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184721v1on0e0)

theorem fixed030184721v6on0e0 : Universal (edge g469) 26 :=
  LeafCertificates.relabel g469 g464 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184721v1on0e0) (by decide)

def g473p4 : Rule (edge g473) :=
  labelled_rule g473 g14 g476 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg476) (by decide) (by decide)

theorem short030184722v1o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184722v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g482) roots030184722v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v1on2 R ht (by omega)

theorem pruned030184722v6on0 : Universal (PendantPivot.Forward (edge g489) roots030184722v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g489) roots030184722v6o g490 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184722v6on0e0)

theorem pruned030184722v11on0 : Universal (PendantPivot.Forward (edge g493) roots030184722v11o 0) 26 :=
  PendantPivot.pruned_certificate (edge g493) roots030184722v11o g494 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184722v11on0e0)

theorem boundg499 : Universal (edge g499) 16 :=
  by_window ([g499p2, g499p5] : List (Rule (edge g499))).get 16 0 8 (by decide) (by decide)

theorem short131402546v2o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra131402546v2o j≤ext) :
    Universal (PendantPivot.Forward (edge g498) roots131402546v2o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v2on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v2on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v2on2 R ht (by omega)

theorem pruned131402546v7on0 : Universal (PendantPivot.Forward (edge g511) roots131402546v7o 0) 26 :=
  PendantPivot.pruned_certificate (edge g511) roots131402546v7o g512 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed131402546v7on0e0)

theorem short131402666v2i (j ext : ℕ) (h : 13+j<15) (ok : prunedExtra131402666v2i j≤ext) :
    Universal (PendantPivot.Forward (edge g516) roots131402666v2i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402666v2in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402666v2in1 R ht (by omega)

theorem boundg527 : Universal (edge g527) 15 :=
  LeafCertificates.relabel g527 g516 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg516) (by decide)

theorem pruned131402666v7in0 : Universal (PendantPivot.Forward (edge g527) roots131402666v7i 0) 26 :=
  PendantPivot.pruned_certificate (edge g527) roots131402666v7i g528 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed131402666v7in0e0)

theorem pruned131402666v7in1 : Universal (PendantPivot.Forward (edge g527) roots131402666v7i 1) 28 :=
  PendantPivot.pruned_certificate (edge g527) roots131402666v7i g529 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed131402666v7in1e0)

theorem boundg541 : Universal (edge g541) 22 :=
  combine_pieces g541 g542 g543 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inl 9, .inl 10, .inl 11]).get
    22 5 (by exact @boundg542) (by exact @boundg543) (by decide) (by decide)

theorem fixed131402672v2in4e0 : Universal (edge g549) 34 :=
  PortOrder.by_crossing ([g549p0, g549p2] : List (Rule (edge g549))).get ([a64] : List (PortOrder.Rule (edge g549))).get 34 17 (by decide) (by decide) (by decide)

def g559p0 : Rule (edge g559) :=
  labelled_rule g559 g14 g567 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @boundg14) (by exact @boundg567) (by decide) (by decide)

def g569p0 : Rule (edge g569) :=
  labelled_rule g569 g14 g570 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @boundg14) (by exact @boundg570) (by decide) (by decide)

def g578p0 : Rule (edge g578) :=
  labelled_rule g578 g14 g579 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg14) (by exact @boundg579) (by decide) (by decide)

def g597p0 : Rule (edge g597) :=
  labelled_rule g597 g14 g598 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg14) (by exact @boundg598) (by decide) (by decide)

theorem case224216634v1i (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra224216634v1i t≤extra) :
    Universal (PendantPivot.Growth (edge g617) 1 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g617))) (p:=1) (edge g618) roots224216634v1i 2
    ⟨label224216634v1i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g618) roots224216634v1i (by exact @boundg618)
    (by omega) (by decide) (fun h => by exact @short224216634v1i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots224216634v1i.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed224216674v1in0e0 : Universal (edge g629) 26 := by
  intro V _ R ht size; exact single g629p8 R ht (by change 26≤_; omega)

theorem boundg641 : Universal (edge g641) 16 :=
  by_window ([g641p2, g641p1, g641p3] : List (Rule (edge g641))).get 16 8 0 (by decide) (by decide)

def g684p8 : Rule (edge g684) :=
  labelled_rule g684 g688 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg688) (by exact @boundg14) (by decide) (by decide)

theorem boundg740 : Universal (edge g740) 16 :=
  ScoreSeed.by_scores ([g740p0, g740p3, g740p2] : List (Rule (edge g740))).get 16 6 8 (by decide) middle48

theorem boundg762 : Universal (edge g762) 24 :=
  by_window ([g762p7, g762p2] : List (Rule (edge g762))).get 24 11 0 (by decide) (by decide)

theorem boundg788 : Universal (edge g788) 15 :=
  ScoreSeed.by_scores ([g788p0, g788p1, g788p6, g788p2] : List (Rule (edge g788))).get 15 7 9 (by decide) middle52

theorem boundg814 : Universal (edge g814) 11 :=
  by_window ([g814p0, g814p1] : List (Rule (edge g814))).get 11 0 3 (by decide) (by decide)

def g816p1 : Rule (edge g816) :=
  labelled_rule g816 g819 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg819) (by exact @boundg55) (by decide) (by decide)

def g812p1 : Rule (edge g812) :=
  labelled_rule g812 g819 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg819) (by exact @boundg22) (by decide) (by decide)

def g832p0 : Rule (edge g832) :=
  labelled_rule g832 g14 g833 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 15 (by exact @boundg14) (by exact @boundg833) (by decide) (by decide)

theorem boundg836 : Universal (edge g836) 14 :=
  by_window ([g836p0, g836p1] : List (Rule (edge g836))).get 14 0 3 (by decide) (by decide)

theorem boundg851 : Universal (edge g851) 17 :=
  by_window ([g851p4, g851p1] : List (Rule (edge g851))).get 17 8 1 (by decide) (by decide)

def g863p5 : Rule (edge g863) :=
  labelled_rule g863 g864 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6]).get
    7 4 (by exact @boundg864) (by exact @boundg45) (by decide) (by decide)

theorem boundg881 : Universal (edge g881) 15 :=
  ScoreSeed.by_scores ([g881p0, g881p5, g881p1, g881p2] : List (Rule (edge g881))).get 15 7 9 (by decide) (PortOrder.turn_middle (D:=edge g881) (E:=edge g882) (by decide) middle61 (by decide))

def g891p1 : Rule (edge g891) :=
  labelled_rule g891 g892 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg892) (by exact @boundg45) (by decide) (by decide)

def g896p1 : Rule (edge g896) :=
  labelled_rule g896 g892 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg892) (by exact @boundg55) (by decide) (by decide)

def g899p1 : Rule (edge g899) :=
  labelled_rule g899 g892 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg892) (by exact @boundg19) (by decide) (by decide)

def g901p1 : Rule (edge g901) :=
  labelled_rule g901 g904 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @boundg904) (by exact @boundg19) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

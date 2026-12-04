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
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer11x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem pruned028385236v0on1 : Universal (PendantPivot.Forward (edge g11) roots028385236v0o 1) 30 :=
  PendantPivot.pruned_certificate (edge g11) roots028385236v0o g13 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed028385236v0on1e0)

theorem pruned329254970v0in2 : Universal (PendantPivot.Forward (edge g39) roots329254970v0i 2) 30 :=
  PendantPivot.pruned_certificate (edge g39) roots329254970v0i g51 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed329254970v0in2e0)

theorem short030184618v1o (j ext : ℕ) (h : 13+j<20) (ok : prunedExtra030184618v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g88) roots030184618v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on4 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on5 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184618v1on6 R ht (by omega)

theorem pruned030184620v1on2 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g124 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184620v1on2e0)

theorem pruned030184620v1on3 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 3) 34 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g125 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184620v1on3e0)

theorem pruned030184620v1on4 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 4) 36 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g126 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184620v1on4e0)

theorem pruned030184620v1on5 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 5) 38 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g127 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18, 19]).get) (by decide) (by decide) (by exact @fixed030184620v1on5e0)

theorem short030184635v1o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184635v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g129) roots030184635v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184635v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184635v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184635v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184635v1on3 R ht (by omega)

theorem pruned030184637v1on2 : Universal (PendantPivot.Forward (edge g154) roots030184637v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g154) roots030184637v1o g157 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184637v1on2e0)

theorem boundg159 : Universal (edge g159) 16 :=
  combine_pieces g159 g160 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg160) (by exact @boundg55) (by decide) (by decide)

theorem boundg180 : Universal (edge g180) 16 :=
  combine_pieces g180 g160 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg160) (by exact @boundg22) (by decide) (by decide)

theorem pruned030184650v6on0 : Universal (PendantPivot.Forward (edge g183) roots030184650v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g183) roots030184650v6o g189 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184650v6on0e0)

theorem pruned030184650v6on3 : Universal (PendantPivot.Forward (edge g183) roots030184650v6o 3) 32 :=
  PendantPivot.pruned_certificate (edge g183) roots030184650v6o g193 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184650v6on3e0)

theorem short030184652v6o (j ext : ℕ) (h : 13+j<19) (ok : prunedExtra030184652v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g202) roots030184652v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on4 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184652v6on5 R ht (by omega)

theorem fixed030184658v1on2e0 : Universal (edge g227) 32 :=
  LeafCertificates.relabel g227 g193 ([0, 1, 7, 8, 14, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184650v6on3e0) (by decide)

theorem fixed030184658v6on2e0 : Universal (edge g231) 32 :=
  LeafCertificates.relabel g231 g193 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184650v6on3e0) (by decide)

theorem pruned030184660v6on2 : Universal (PendantPivot.Forward (edge g233) roots030184660v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g233) roots030184660v6o g236 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184660v6on2e0)

def g246p10 : Rule (edge g246) :=
  labelled_rule g246 g14 g251 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg14) (by exact @boundg251) (by decide) (by decide)

theorem pruned030184666v1on3 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 3) 34 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g252 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184666v1on3e0)

theorem pruned030184666v1on4 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 4) 36 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g255 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184666v1on4e0)

theorem pruned030184666v1on5 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 5) 38 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g258 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18, 19]).get) (by decide) (by decide) (by exact @fixed030184666v1on5e0)

theorem fixed030184668v1on4e0 : Universal (edge g268) 34 :=
  LeafCertificates.relabel g268 g252 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184666v1on3e0) (by decide)

theorem fixed030184668v1on5e0 : Universal (edge g269) 36 :=
  LeafCertificates.relabel g269 g255 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @fixed030184666v1on4e0) (by decide)

theorem fixed030184668v1on6e0 : Universal (edge g270) 38 :=
  LeafCertificates.relabel g270 g258 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19]).get false (by decide) (by decide) (by exact @fixed030184666v1on5e0) (by decide)

def g278p10 : Rule (edge g278) :=
  labelled_rule g278 g14 g282 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg14) (by exact @boundg282) (by decide) (by decide)

theorem pruned030184679v1on3 : Universal (PendantPivot.Forward (edge g272) roots030184679v1o 3) 34 :=
  PendantPivot.pruned_certificate (edge g272) roots030184679v1o g284 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184679v1on3e0)

theorem fixed030184679v6on3e0 : Universal (edge g291) 34 :=
  LeafCertificates.relabel g291 g284 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184679v1on3e0) (by decide)

theorem fixed030184681v1on4e0 : Universal (edge g298) 34 :=
  LeafCertificates.relabel g298 g284 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184679v1on3e0) (by decide)

theorem fixed030184681v6on2e0 : Universal (edge g306) 32 :=
  PortOrder.by_crossing ([g306p0, g306p1, g306p2, g306p10] : List (Rule (edge g306))).get ([a36] : List (PortOrder.Rule (edge g306))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed030184683v6on2e0 : Universal (edge g322) 32 :=
  PortOrder.by_crossing ([g322p0, g322p1, g322p2, g322p10] : List (Rule (edge g322))).get ([a39] : List (PortOrder.Rule (edge g322))).get 32 16 (by decide) (by decide) (by decide)

theorem pruned030184690v6on0 : Universal (PendantPivot.Forward (edge g339) roots030184690v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g339) roots030184690v6o g340 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184690v6on0e0)

theorem pruned030184692v6on4 : Universal (PendantPivot.Forward (edge g345) roots030184692v6o 4) 34 :=
  PendantPivot.pruned_certificate (edge g345) roots030184692v6o g352 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184692v6on4e0)

theorem pruned030184698v1on3 : Universal (PendantPivot.Forward (edge g354) roots030184698v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g354) roots030184698v1o g367 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184698v1on3e0)

theorem fixed030184700v1on2e0 : Universal (edge g376) 32 :=
  LeafCertificates.relabel g376 g367 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184698v1on3e0) (by decide)

theorem boundg378 : Universal (edge g378) 16 :=
  combine_pieces g378 g379 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg379) (by exact @boundg55) (by decide) (by decide)

theorem boundg395 : Universal (edge g395) 16 :=
  combine_pieces g395 g379 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg379) (by exact @boundg22) (by decide) (by decide)

theorem case030184709v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184709v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g394) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g394)) (p:=6) (edge g398) roots030184709v6o 2
    ⟨label030184709v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g398) roots030184709v6o (by exact @boundg398)
    (by omega) (by decide) (fun h => by exact @short030184709v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184709v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184713v1o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184713v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g410) roots030184713v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184713v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184713v1on1 R ht (by omega)

theorem short030184713v6o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184713v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g413) roots030184713v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184713v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184713v6on1 R ht (by omega)

def g425p5 : Rule (edge g425) :=
  labelled_rule g425 g19 g428 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 20 (by exact @boundg19) (by exact @boundg428) (by decide) (by decide)

theorem boundg429 : Universal (edge g429) 20 :=
  LeafCertificates.relabel g429 g428 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 5, 6, 7, 13, 14]).get false (by decide) (by decide) (by exact @boundg428) (by decide)

theorem boundg434 : Universal (edge g434) 17 :=
  LeafCertificates.relabel g434 g430 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg430) (by decide)

def g445p4 : Rule (edge g445) :=
  labelled_rule g445 g14 g448 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg14) (by exact @boundg448) (by decide) (by decide)

theorem short030184721v1o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184721v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g463) roots030184721v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v1on2 R ht (by omega)

theorem pruned030184721v6on0 : Universal (PendantPivot.Forward (edge g468) roots030184721v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g468) roots030184721v6o g469 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184721v6on0e0)

theorem boundg473 : Universal (edge g473) 16 :=
  ScoreSeed.by_scores ([g473p1, g473p0, g473p4] : List (Rule (edge g473))).get 16 4 8 (by decide) middle22

theorem short030184722v6o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184722v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g489) roots030184722v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v6on2 R ht (by omega)

theorem short030184722v11o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184722v11o j≤ext) :
    Universal (PendantPivot.Forward (edge g493) roots030184722v11o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v11on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v11on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184722v11on2 R ht (by omega)

theorem boundg498 : Universal (edge g498) 16 :=
  combine_pieces g498 g499 g55 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg499) (by exact @boundg55) (by decide) (by decide)

theorem short131402546v7o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra131402546v7o j≤ext) :
    Universal (PendantPivot.Forward (edge g511) roots131402546v7o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v7on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v7on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402546v7on2 R ht (by omega)

theorem case131402666v2i (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra131402666v2i t≤extra) :
    Universal (PendantPivot.Growth (edge g515) 2 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g515))) (p:=2) (edge g516) roots131402666v2i 2
    ⟨label131402666v2i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=15) (a:=2+r) (t:=t) (extra:=extra) (edge g516) roots131402666v2i (by exact @boundg516)
    (by omega) (by decide) (fun h => by exact @short131402666v2i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots131402666v2i.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short131402666v7i (j ext : ℕ) (h : 13+j<15) (ok : prunedExtra131402666v7i j≤ext) :
    Universal (PendantPivot.Forward (edge g527) roots131402666v7i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402666v7in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402666v7in1 R ht (by omega)

def g539p1 : Rule (edge g539) :=
  labelled_rule g539 g14 g541 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @boundg14) (by exact @boundg541) (by decide) (by decide)

theorem pruned131402672v2in4 : Universal (PendantPivot.Forward (edge g531) roots131402672v2i 4) 34 :=
  PendantPivot.pruned_certificate (edge g531) roots131402672v2i g549 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed131402672v2in4e0)

theorem fixed213639142v3on1e0 : Universal (edge g559) 28 :=
  PortOrder.by_crossing ([g559p9, g559p2, g559p0] : List (Rule (edge g559))).get ([a65] : List (PortOrder.Rule (edge g559))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed213639142v3on2e0 : Universal (edge g569) 30 :=
  ScoreSeed.by_scores ([g569p0, g569p3, g569p2] : List (Rule (edge g569))).get 30 12 16 (by decide) middle27

theorem fixed213639142v3on3e0 : Universal (edge g578) 32 :=
  ScoreSeed.by_scores ([g578p0, g578p1, g578p2, g578p3, g578p8, g578p9] : List (Rule (edge g578))).get 32 12 17 (by decide) growfixed213639142v3on3e0

theorem fixed213639142v3on4e0 : Universal (edge g597) 34 :=
  ScoreSeed.by_scores ([g597p0, g597p1, g597p2, g597p3, g597p8] : List (Rule (edge g597))).get 34 13 17 (by decide) growfixed213639142v3on4e0

noncomputable def site224216634v1i : PendantPivot.Record :=
  ⟨"c16-224216634",g617,1,false,0,prunedExtra224216634v1i,fun r t extra h ok => by exact @case224216634v1i r t extra h ok⟩

theorem pruned224216674v1in0 : Universal (PendantPivot.Forward (edge g628) roots224216674v1i 0) 26 :=
  PendantPivot.pruned_certificate (edge g628) roots224216674v1i g629 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed224216674v1in0e0)

theorem boundg640 : Universal (edge g640) 16 :=
  combine_pieces g640 g641 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @boundg641) (by exact @boundg45) (by decide) (by decide)

theorem boundg670 : Universal (edge g670) 16 :=
  LeafCertificates.relabel g670 g160 ([0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @boundg160) (by decide)

theorem boundg684 : Universal (edge g684) 19 :=
  ScoreSeed.by_scores ([g684p0, g684p7, g684p1, g684p8] : List (Rule (edge g684))).get 19 9 12 (by decide) middle39

def g736p2 : Rule (edge g736) :=
  labelled_rule g736 g740 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 0 (by exact @boundg740) (by exact @boundg14) (by decide) (by decide)

def g759p2 : Rule (edge g759) :=
  labelled_rule g759 g762 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg762) (by exact @boundg14) (by decide) (by decide)

def g786p2 : Rule (edge g786) :=
  labelled_rule g786 g788 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg788) (by exact @boundg14) (by decide) (by decide)

theorem boundg813 : Universal (edge g813) 11 :=
  combine_pieces g813 g814 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7]).get
    11 2 (by exact @boundg814) (by exact @boundg55) (by decide) (by decide)

theorem boundg816 : Universal (edge g816) 21 :=
  by_window ([g816p5, g816p1] : List (Rule (edge g816))).get 21 9 2 (by decide) (by decide)

theorem boundg835 : Universal (edge g835) 14 :=
  combine_pieces g835 g836 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg836) (by exact @boundg55) (by decide) (by decide)

def g845p10 : Rule (edge g845) :=
  labelled_rule g845 g851 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11]).get
    17 0 (by exact @boundg851) (by exact @boundg14) (by decide) (by decide)

theorem boundg863 : Universal (edge g863) 17 :=
  by_window ([g863p5, g863p1] : List (Rule (edge g863))).get 17 7 1 (by decide) (by decide)

def g878p6 : Rule (edge g878) :=
  labelled_rule g878 g881 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @boundg881) (by exact @boundg14) (by decide) (by decide)

theorem boundg913 : Universal (edge g913) 22 :=
  ScoreSeed.by_scores ([g913p0, g913p5, g913p1, g913p2] : List (Rule (edge g913))).get 22 10 13 (by decide) middle68

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

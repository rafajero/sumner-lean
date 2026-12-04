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
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g13p3 : Rule (edge g13) :=
  labelled_rule g13 g24 g14 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg24) (by exact @boundg14) (by decide) (by decide)

def g51p7 : Rule (edge g51) :=
  labelled_rule g51 g58 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg58) (by exact @boundg14) (by decide) (by decide)

theorem fixed030184618v1on0e0 : Universal (edge g92) 26 :=
  by_window ([g92p4, g92p0] : List (Rule (edge g92))).get 26 0 13 (by decide) (by decide)

theorem fixed030184618v1on3e0 : Universal (edge g97) 32 :=
  PortOrder.by_crossing ([g97p0, g97p1, g97p4, g97p9] : List (Rule (edge g97))).get ([a4] : List (PortOrder.Rule (edge g97))).get 32 16 (by decide) (by decide) (by decide)

theorem fixed030184618v1on4e0 : Universal (edge g105) 34 :=
  PortOrder.by_crossing ([g105p0, g105p1] : List (Rule (edge g105))).get ([a5] : List (PortOrder.Rule (edge g105))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed030184618v1on5e0 : Universal (edge g110) 36 :=
  PortOrder.by_crossing ([g110p0, g110p1] : List (Rule (edge g110))).get ([a6] : List (PortOrder.Rule (edge g110))).get 36 18 (by decide) (by decide) (by decide)

theorem fixed030184618v1on6e0 : Universal (edge g115) 38 :=
  PortOrder.by_crossing ([g115p0, g115p1] : List (Rule (edge g115))).get ([a7] : List (PortOrder.Rule (edge g115))).get 38 19 (by decide) (by decide) (by decide)

theorem fixed030184635v1on3e0 : Universal (edge g146) 32 :=
  PortOrder.by_crossing ([g146p0, g146p1, g146p4, g146p9] : List (Rule (edge g146))).get ([a10] : List (PortOrder.Rule (edge g146))).get 32 16 (by decide) (by decide) (by decide)

def g160p2 : Rule (edge g160) :=
  labelled_rule g160 g14 g164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg164) (by decide) (by decide)

theorem short030184648v1o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184648v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g159) roots030184648v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184648v1on2 R ht (by omega)

theorem pruned030184648v6on0 : Universal (PendantPivot.Forward (edge g175) roots030184648v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g175) roots030184648v6o g176 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184648v6on0e0)

def g189p0 : Rule (edge g189) :=
  labelled_rule g189 g14 g183 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @boundg14) (by exact @boundg183) (by decide) (by decide)

def g193p0 : Rule (edge g193) :=
  labelled_rule g193 g14 g194 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg14) (by exact @boundg194) (by decide) (by decide)

def g193p9 : Rule (edge g193) :=
  labelled_rule g193 g45 g197 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg45) (by exact @boundg197) (by decide) (by decide)

theorem pruned030184652v6on0 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g205 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184652v6on0e0)

theorem fixed030184652v6on3e0 : Universal (edge g210) 32 :=
  PortOrder.by_crossing ([g210p0, g210p1, g210p2, g210p9] : List (Rule (edge g210))).get ([a19] : List (PortOrder.Rule (edge g210))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg228 : Universal (edge g228) 17 :=
  LeafCertificates.relabel g228 g224 ([0, 4, 5, 6, 7, 8, 1, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg224) (by decide)

theorem pruned030184660v6on3 : Universal (PendantPivot.Forward (edge g233) roots030184660v6o 3) 34 :=
  PendantPivot.pruned_certificate (edge g233) roots030184660v6o g237 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184660v6on3e0)

theorem pruned030184660v6on4 : Universal (PendantPivot.Forward (edge g233) roots030184660v6o 4) 36 :=
  PendantPivot.pruned_certificate (edge g233) roots030184660v6o g238 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184660v6on4e0)

def g246p0 : Rule (edge g246) :=
  labelled_rule g246 g14 g247 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg14) (by exact @boundg247) (by decide) (by decide)

theorem boundg249 : Universal (edge g249) 22 :=
  combine_pieces g249 g250 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 4 (by exact @boundg250) (by exact @boundg45) (by decide) (by decide)

def g252p0 : Rule (edge g252) :=
  labelled_rule g252 g14 g253 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg14) (by exact @boundg253) (by decide) (by decide)

def g255p0 : Rule (edge g255) :=
  labelled_rule g255 g14 g256 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @boundg14) (by exact @boundg256) (by decide) (by decide)

def g258p0 : Rule (edge g258) :=
  labelled_rule g258 g14 g259 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @boundg14) (by exact @boundg259) (by decide) (by decide)

def g278p0 : Rule (edge g278) :=
  labelled_rule g278 g14 g279 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg14) (by exact @boundg279) (by decide) (by decide)

theorem boundg281 : Universal (edge g281) 22 :=
  combine_pieces g281 g250 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 3 (by exact @boundg250) (by exact @boundg22) (by decide) (by decide)

theorem boundg283 : Universal (edge g283) 20 :=
  LeafCertificates.relabel g283 g197 ([0, 1, 7, 8, 9, 2, 4, 5, 6, 3, 10, 11]).get false (by decide) (by decide) (by exact @boundg197) (by decide)

def g284p0 : Rule (edge g284) :=
  labelled_rule g284 g14 g285 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg14) (by exact @boundg285) (by decide) (by decide)

theorem boundg287 : Universal (edge g287) 18 :=
  LeafCertificates.relabel g287 g272 ([0, 4, 5, 6, 7, 8, 1, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @boundg272) (by decide)

theorem pruned030184679v6on0 : Universal (PendantPivot.Forward (edge g287) roots030184679v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g287) roots030184679v6o g288 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184679v6on0e0)

theorem pruned030184679v6on1 : Universal (PendantPivot.Forward (edge g287) roots030184679v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g287) roots030184679v6o g289 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184679v6on1e0)

theorem pruned030184681v1on1 : Universal (PendantPivot.Forward (edge g293) roots030184681v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g293) roots030184681v1o g295 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184681v1on1e0)

theorem pruned030184681v1on2 : Universal (PendantPivot.Forward (edge g293) roots030184681v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g293) roots030184681v1o g296 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184681v1on2e0)

theorem boundg309 : Universal (edge g309) 22 :=
  combine_pieces g309 g250 g55 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 2 (by exact @boundg250) (by exact @boundg55) (by decide) (by decide)

theorem boundg325 : Universal (edge g325) 22 :=
  combine_pieces g325 g250 g19 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    22 1 (by exact @boundg250) (by exact @boundg19) (by decide) (by decide)

def g322p10 : Rule (edge g322) :=
  labelled_rule g322 g14 g326 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg14) (by exact @boundg326) (by decide) (by decide)

theorem fixed030184683v6on3e0 : Universal (edge g328) 34 :=
  PortOrder.by_crossing ([g328p0, g328p1] : List (Rule (edge g328))).get ([a40] : List (PortOrder.Rule (edge g328))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed030184690v1on0e0 : Universal (edge g333) 26 := by
  intro V _ R ht size; exact single g333p9 R ht (by change 26≤_; omega)

theorem pruned030184692v6on0 : Universal (PendantPivot.Forward (edge g345) roots030184692v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g345) roots030184692v6o g346 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184692v6on0e0)

def g367p0 : Rule (edge g367) :=
  labelled_rule g367 g14 g368 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg14) (by exact @boundg368) (by decide) (by decide)

def g367p9 : Rule (edge g367) :=
  labelled_rule g367 g22 g371 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @boundg22) (by exact @boundg371) (by decide) (by decide)

def g379p2 : Rule (edge g379) :=
  labelled_rule g379 g14 g381 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg14) (by exact @boundg381) (by decide) (by decide)

theorem short030184707v1o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184707v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g378) roots030184707v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184707v1on2 R ht (by omega)

theorem pruned030184707v6on0 : Universal (PendantPivot.Forward (edge g390) roots030184707v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g390) roots030184707v6o g391 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184707v6on0e0)

theorem short030184709v1o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184709v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g395) roots030184709v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184709v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184709v1on1 R ht (by omega)

theorem boundg398 : Universal (edge g398) 16 :=
  combine_pieces g398 g399 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg399) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184709v6on1 : Universal (PendantPivot.Forward (edge g398) roots030184709v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g398) roots030184709v6o g407 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184709v6on1e0)

theorem pruned030184709v6on2 : Universal (PendantPivot.Forward (edge g398) roots030184709v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g398) roots030184709v6o g408 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184709v6on2e0)

theorem boundg410 : Universal (edge g410) 16 :=
  combine_pieces g410 g399 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg399) (by exact @boundg22) (by decide) (by decide)

theorem fixed030184713v1on0e0 : Universal (edge g411) 28 :=
  LeafCertificates.relabel g411 g407 ([0, 1, 7, 8, 14, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184709v6on1e0) (by decide)

theorem fixed030184713v1on1e0 : Universal (edge g412) 30 :=
  LeafCertificates.relabel g412 g408 ([0, 1, 7, 8, 14, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184709v6on2e0) (by decide)

theorem fixed030184713v6on0e0 : Universal (edge g414) 28 :=
  LeafCertificates.relabel g414 g407 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184709v6on1e0) (by decide)

theorem fixed030184713v6on1e0 : Universal (edge g415) 30 :=
  LeafCertificates.relabel g415 g408 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184709v6on2e0) (by decide)

theorem boundg417 : Universal (edge g417) 17 :=
  combine_pieces g417 g418 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg418) (by exact @boundg22) (by decide) (by decide)

theorem boundg426 : Universal (edge g426) 17 :=
  combine_pieces g426 g418 g98 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4]).get
    17 5 (by exact @boundg418) (by exact @boundg98) (by decide) (by decide)

theorem pruned030184714v6on0 : Universal (PendantPivot.Forward (edge g430) roots030184714v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g430) roots030184714v6o g431 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184714v6on0e0)

theorem pruned030184714v6on1 : Universal (PendantPivot.Forward (edge g430) roots030184714v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g430) roots030184714v6o g432 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184714v6on1e0)

theorem pruned030184714v11on0 : Universal (PendantPivot.Forward (edge g434) roots030184714v11o 0) 28 :=
  PendantPivot.pruned_certificate (edge g434) roots030184714v11o g435 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184714v11on0e0)

theorem pruned030184714v11on1 : Universal (PendantPivot.Forward (edge g434) roots030184714v11o 1) 30 :=
  PendantPivot.pruned_certificate (edge g434) roots030184714v11o g436 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184714v11on1e0)

theorem boundg439 : Universal (edge g439) 17 :=
  combine_pieces g439 g418 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg418) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184716v1on1 : Universal (PendantPivot.Forward (edge g439) roots030184716v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g439) roots030184716v1o g441 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184716v1on1e0)

theorem pruned030184716v1on2 : Universal (PendantPivot.Forward (edge g439) roots030184716v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g439) roots030184716v1o g442 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184716v1on2e0)

def g448p0 : Rule (edge g448) :=
  labelled_rule g448 g451 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg451) (by exact @boundg14) (by decide) (by decide)

theorem short030184716v6o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184716v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g444) roots030184716v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v6on1 R ht (by omega)

theorem pruned030184716v11on0 : Universal (PendantPivot.Forward (edge g459) roots030184716v11o 0) 28 :=
  PendantPivot.pruned_certificate (edge g459) roots030184716v11o g460 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184716v11on0e0)

theorem pruned030184716v11on1 : Universal (PendantPivot.Forward (edge g459) roots030184716v11o 1) 30 :=
  PendantPivot.pruned_certificate (edge g459) roots030184716v11o g461 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184716v11on1e0)

theorem fixed030184721v1on0e0 : Universal (edge g464) 26 := by
  intro V _ R ht size; exact single g464p9 R ht (by change 25≤_; omega)

theorem pruned030184721v1on1 : Universal (PendantPivot.Forward (edge g463) roots030184721v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g463) roots030184721v1o g466 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184721v1on1e0)

theorem pruned030184721v1on2 : Universal (PendantPivot.Forward (edge g463) roots030184721v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g463) roots030184721v1o g467 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184721v1on2e0)

theorem pruned030184721v6on1 : Universal (PendantPivot.Forward (edge g468) roots030184721v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g468) roots030184721v6o g470 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184721v6on1e0)

theorem pruned030184721v6on2 : Universal (PendantPivot.Forward (edge g468) roots030184721v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g468) roots030184721v6o g471 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184721v6on2e0)

theorem boundg476 : Universal (edge g476) 14 :=
  by_window ([g476p5, g476p4] : List (Rule (edge g476))).get 14 0 7 (by decide) (by decide)

theorem pruned030184722v1on0 : Universal (PendantPivot.Forward (edge g482) roots030184722v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g482) roots030184722v1o g484 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184722v1on0e0)

theorem fixed030184722v6on0e0 : Universal (edge g490) 26 :=
  LeafCertificates.relabel g490 g484 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184722v1on0e0) (by decide)

theorem fixed030184722v11on0e0 : Universal (edge g494) 26 :=
  LeafCertificates.relabel g494 g484 ([0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2, 3]).get false (by decide) (by decide) (by exact @fixed030184722v1on0e0) (by decide)

def g499p5 : Rule (edge g499) :=
  labelled_rule g499 g14 g502 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @boundg14) (by exact @boundg502) (by decide) (by decide)

theorem pruned131402546v2on0 : Universal (PendantPivot.Forward (edge g498) roots131402546v2o 0) 26 :=
  PendantPivot.pruned_certificate (edge g498) roots131402546v2o g506 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed131402546v2on0e0)

theorem fixed131402546v7on0e0 : Universal (edge g512) 26 :=
  LeafCertificates.relabel g512 g506 ([0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed131402546v2on0e0) (by decide)

theorem pruned131402546v7on1 : Universal (PendantPivot.Forward (edge g511) roots131402546v7o 1) 28 :=
  PendantPivot.pruned_certificate (edge g511) roots131402546v7o g513 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed131402546v7on1e0)

theorem pruned131402546v7on2 : Universal (PendantPivot.Forward (edge g511) roots131402546v7o 2) 30 :=
  PendantPivot.pruned_certificate (edge g511) roots131402546v7o g514 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed131402546v7on2e0)

theorem boundg516 : Universal (edge g516) 15 :=
  combine_pieces g516 g517 g55 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg517) (by exact @boundg55) (by decide) (by decide)

theorem pruned131402666v2in0 : Universal (PendantPivot.Forward (edge g516) roots131402666v2i 0) 26 :=
  PendantPivot.pruned_certificate (edge g516) roots131402666v2i g525 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed131402666v2in0e0)

theorem pruned131402666v2in1 : Universal (PendantPivot.Forward (edge g516) roots131402666v2i 1) 28 :=
  PendantPivot.pruned_certificate (edge g516) roots131402666v2i g526 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed131402666v2in1e0)

theorem fixed131402666v7in0e0 : Universal (edge g528) 26 :=
  LeafCertificates.relabel g528 g525 ([0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed131402666v2in0e0) (by decide)

theorem fixed131402666v7in1e0 : Universal (edge g529) 28 :=
  LeafCertificates.relabel g529 g526 ([0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed131402666v2in1e0) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

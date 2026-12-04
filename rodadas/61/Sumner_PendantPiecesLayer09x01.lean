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
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg24 : Universal (edge g24) 24 :=
  ScoreSeed.by_scores ([g24p0, g24p1, g24p6] : List (Rule (edge g24))).get 24 9 14 (by decide) (PortOrder.turn_middle (D:=edge g24) (E:=edge g25) (by decide) middle0 (by decide))

theorem boundg58 : Universal (edge g58) 26 :=
  ScoreSeed.by_scores ([g58p0, g58p1, g58p8, g58p7] : List (Rule (edge g58))).get 26 12 14 (by decide) middle2

def g92p0 : Rule (edge g92) :=
  labelled_rule g92 g14 g88 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg14) (by exact @boundg88) (by decide) (by decide)

def g97p0 : Rule (edge g97) :=
  labelled_rule g97 g14 g99 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @boundg14) (by exact @boundg99) (by decide) (by decide)

def g105p0 : Rule (edge g105) :=
  labelled_rule g105 g14 g107 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @boundg14) (by exact @boundg107) (by decide) (by decide)

def g110p0 : Rule (edge g110) :=
  labelled_rule g110 g14 g112 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @boundg14) (by exact @boundg112) (by decide) (by decide)

def g115p0 : Rule (edge g115) :=
  labelled_rule g115 g14 g117 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @boundg14) (by exact @boundg117) (by decide) (by decide)

def g146p0 : Rule (edge g146) :=
  labelled_rule g146 g14 g147 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg14) (by exact @boundg147) (by decide) (by decide)

def g146p4 : Rule (edge g146) :=
  labelled_rule g146 g22 g149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 21 (by exact @boundg22) (by exact @boundg149) (by decide) (by decide)

theorem pruned030184637v1on0 : Universal (PendantPivot.Forward (edge g154) roots030184637v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g154) roots030184637v1o g155 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184637v1on0e0)

theorem pruned030184637v1on1 : Universal (PendantPivot.Forward (edge g154) roots030184637v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g154) roots030184637v1o g156 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184637v1on1e0)

theorem boundg164 : Universal (edge g164) 14 :=
  by_window ([g164p1, g164p5, g164p2] : List (Rule (edge g164))).get 14 0 7 (by decide) (by decide)

theorem pruned030184648v1on0 : Universal (PendantPivot.Forward (edge g159) roots030184648v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g159) roots030184648v1o g167 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184648v1on0e0)

theorem fixed030184648v6on0e0 : Universal (edge g176) 26 :=
  LeafCertificates.relabel g176 g167 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184648v1on0e0) (by decide)

theorem short030184650v1o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184650v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g180) roots030184650v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v1on1 R ht (by omega)

theorem boundg183 : Universal (edge g183) 17 :=
  combine_pieces g183 g184 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg184) (by exact @boundg55) (by decide) (by decide)

theorem boundg194 : Universal (edge g194) 17 :=
  combine_pieces g194 g184 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    17 5 (by exact @boundg184) (by exact @boundg98) (by decide) (by decide)

def g193p2 : Rule (edge g193) :=
  labelled_rule g193 g19 g196 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 21 (by exact @boundg19) (by exact @boundg196) (by decide) (by decide)

theorem boundg197 : Universal (edge g197) 20 :=
  ScoreSeed.by_scores ([g197p0, g197p1] : List (Rule (edge g197))).get 20 7 10 (by decide) middle9

theorem fixed030184652v6on0e0 : Universal (edge g205) 26 := by
  intro V _ R ht size; exact single g205p2 R ht (by change 26≤_; omega)

def g210p2 : Rule (edge g210) :=
  labelled_rule g210 g14 g213 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 21 (by exact @boundg14) (by exact @boundg213) (by decide) (by decide)

def g210p9 : Rule (edge g210) :=
  labelled_rule g210 g45 g214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 22 (by exact @boundg45) (by exact @boundg214) (by decide) (by decide)

theorem pruned030184652v6on4 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 4) 34 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g217 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184652v6on4e0)

theorem pruned030184652v6on5 : Universal (PendantPivot.Forward (edge g202) roots030184652v6o 5) 36 :=
  PendantPivot.pruned_certificate (edge g202) roots030184652v6o g220 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184652v6on5e0)

theorem boundg224 : Universal (edge g224) 17 :=
  combine_pieces g224 g184 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg184) (by exact @boundg22) (by decide) (by decide)

theorem fixed030184660v6on3e0 : Universal (edge g237) 34 :=
  LeafCertificates.relabel g237 g217 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15, 16, 17]).get false (by decide) (by decide) (by exact @fixed030184652v6on4e0) (by decide)

theorem fixed030184660v6on4e0 : Universal (edge g238) 36 :=
  LeafCertificates.relabel g238 g220 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 9, 10, 11, 12, 13, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @fixed030184652v6on5e0) (by decide)

theorem boundg240 : Universal (edge g240) 20 :=
  combine_pieces g240 g241 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 3 (by exact @boundg241) (by exact @boundg22) (by decide) (by decide)

theorem boundg247 : Universal (edge g247) 20 :=
  combine_pieces g247 g241 g98 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4]).get
    20 5 (by exact @boundg241) (by exact @boundg98) (by decide) (by decide)

theorem boundg250 : Universal (edge g250) 22 :=
  LeafCertificates.relabel g250 g214 ([0, 1, 7, 8, 9, 2, 3, 4, 5, 6, 10, 11]).get false (by decide) (by decide) (by exact @boundg214) (by decide)

theorem boundg253 : Universal (edge g253) 20 :=
  combine_pieces g253 g241 g106 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @boundg241) (by exact @boundg106) (by decide) (by decide)

theorem boundg256 : Universal (edge g256) 20 :=
  combine_pieces g256 g241 g111 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @boundg241) (by exact @boundg111) (by decide) (by decide)

theorem boundg259 : Universal (edge g259) 20 :=
  combine_pieces g259 g241 g116 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    20 8 (by exact @boundg241) (by exact @boundg116) (by decide) (by decide)

theorem boundg262 : Universal (edge g262) 20 :=
  combine_pieces g262 g241 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 2 (by exact @boundg241) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184668v1on1 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g265 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184668v1on1e0)

theorem pruned030184668v1on2 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g266 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184668v1on2e0)

theorem boundg272 : Universal (edge g272) 18 :=
  combine_pieces g272 g273 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 3 (by exact @boundg273) (by exact @boundg22) (by decide) (by decide)

theorem pruned030184679v1on0 : Universal (PendantPivot.Forward (edge g272) roots030184679v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g272) roots030184679v1o g276 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184679v1on0e0)

theorem pruned030184679v1on1 : Universal (PendantPivot.Forward (edge g272) roots030184679v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g272) roots030184679v1o g277 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184679v1on1e0)

theorem boundg279 : Universal (edge g279) 18 :=
  combine_pieces g279 g273 g98 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4]).get
    18 5 (by exact @boundg273) (by exact @boundg98) (by decide) (by decide)

theorem boundg285 : Universal (edge g285) 18 :=
  combine_pieces g285 g273 g106 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4, .inr 5]).get
    18 6 (by exact @boundg273) (by exact @boundg106) (by decide) (by decide)

theorem fixed030184679v6on0e0 : Universal (edge g288) 28 :=
  LeafCertificates.relabel g288 g276 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed030184679v1on0e0) (by decide)

theorem fixed030184679v6on1e0 : Universal (edge g289) 30 :=
  LeafCertificates.relabel g289 g277 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184679v1on1e0) (by decide)

theorem boundg293 : Universal (edge g293) 18 :=
  combine_pieces g293 g273 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @boundg273) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184681v1on0 : Universal (PendantPivot.Forward (edge g293) roots030184681v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g293) roots030184681v1o g294 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184681v1on0e0)

theorem fixed030184681v1on1e0 : Universal (edge g295) 28 :=
  LeafCertificates.relabel g295 g276 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4]).get false (by decide) (by decide) (by exact @fixed030184679v1on0e0) (by decide)

theorem fixed030184681v1on2e0 : Universal (edge g296) 30 :=
  LeafCertificates.relabel g296 g277 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15]).get false (by decide) (by decide) (by exact @fixed030184679v1on1e0) (by decide)

def g306p0 : Rule (edge g306) :=
  labelled_rule g306 g14 g307 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @boundg14) (by exact @boundg307) (by decide) (by decide)

def g306p10 : Rule (edge g306) :=
  labelled_rule g306 g14 g310 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @boundg14) (by exact @boundg310) (by decide) (by decide)

def g322p0 : Rule (edge g322) :=
  labelled_rule g322 g14 g323 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @boundg14) (by exact @boundg323) (by decide) (by decide)

theorem boundg326 : Universal (edge g326) 20 :=
  combine_pieces g326 g327 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10, .inl 11]).get
    20 4 (by exact @boundg327) (by exact @boundg45) (by decide) (by decide)

def g328p0 : Rule (edge g328) :=
  labelled_rule g328 g14 g329 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @boundg14) (by exact @boundg329) (by decide) (by decide)

def g333p9 : Rule (edge g333) :=
  labelled_rule g333 g14 g334 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg334) (by decide) (by decide)

theorem pruned030184690v1on1 : Universal (PendantPivot.Forward (edge g332) roots030184690v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g332) roots030184690v1o g336 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184690v1on1e0)

theorem pruned030184690v1on2 : Universal (PendantPivot.Forward (edge g332) roots030184690v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g332) roots030184690v1o g337 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184690v1on2e0)

theorem boundg339 : Universal (edge g339) 17 :=
  LeafCertificates.relabel g339 g332 ([0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg332) (by decide)

theorem pruned030184690v6on1 : Universal (PendantPivot.Forward (edge g339) roots030184690v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g339) roots030184690v6o g341 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184690v6on1e0)

theorem pruned030184690v6on2 : Universal (PendantPivot.Forward (edge g339) roots030184690v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g339) roots030184690v6o g342 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184690v6on2e0)

theorem fixed030184692v6on0e0 : Universal (edge g346) 26 := by
  intro V _ R ht size; exact single g346p9 R ht (by change 26≤_; omega)

theorem boundg354 : Universal (edge g354) 17 :=
  combine_pieces g354 g355 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg355) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184698v1on0 : Universal (PendantPivot.Forward (edge g354) roots030184698v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g354) roots030184698v1o g362 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184698v1on0e0)

theorem boundg368 : Universal (edge g368) 17 :=
  combine_pieces g368 g355 g98 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    17 5 (by exact @boundg355) (by exact @boundg98) (by decide) (by decide)

def g367p4 : Rule (edge g367) :=
  labelled_rule g367 g22 g370 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @boundg22) (by exact @boundg370) (by decide) (by decide)

theorem boundg371 : Universal (edge g371) 20 :=
  LeafCertificates.relabel g371 g370 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg370) (by decide)

theorem boundg373 : Universal (edge g373) 17 :=
  combine_pieces g373 g355 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg355) (by exact @boundg22) (by decide) (by decide)

theorem pruned030184700v1on0 : Universal (PendantPivot.Forward (edge g373) roots030184700v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g373) roots030184700v1o g374 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184700v1on0e0)

theorem pruned030184700v1on1 : Universal (PendantPivot.Forward (edge g373) roots030184700v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g373) roots030184700v1o g375 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184700v1on1e0)

theorem boundg381 : Universal (edge g381) 13 :=
  ScoreSeed.by_scores ([g381p0, g381p1, g381p5, g381p2] : List (Rule (edge g381))).get 13 3 6 (by decide) middle16

theorem pruned030184707v1on0 : Universal (PendantPivot.Forward (edge g378) roots030184707v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g378) roots030184707v1o g385 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184707v1on0e0)

theorem fixed030184707v6on0e0 : Universal (edge g391) 26 :=
  LeafCertificates.relabel g391 g385 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184707v1on0e0) (by decide)

theorem pruned030184707v6on1 : Universal (PendantPivot.Forward (edge g390) roots030184707v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g390) roots030184707v6o g392 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184707v6on1e0)

theorem pruned030184707v6on2 : Universal (PendantPivot.Forward (edge g390) roots030184707v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g390) roots030184707v6o g393 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184707v6on2e0)

theorem pruned030184709v1on0 : Universal (PendantPivot.Forward (edge g395) roots030184709v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g395) roots030184709v1o g396 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184709v1on0e0)

theorem pruned030184709v1on1 : Universal (PendantPivot.Forward (edge g395) roots030184709v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g395) roots030184709v1o g397 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184709v1on1e0)

theorem boundg399 : Universal (edge g399) 16 :=
  ScoreSeed.by_scores ([g399p1, g399p0, g399p2] : List (Rule (edge g399))).get 16 4 8 (by decide) middle17

theorem pruned030184709v6on0 : Universal (PendantPivot.Forward (edge g398) roots030184709v6o 0) 26 :=
  PendantPivot.pruned_certificate (edge g398) roots030184709v6o g405 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184709v6on0e0)

theorem fixed030184709v6on1e0 : Universal (edge g407) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g407))).get ([a46] : List (PortOrder.Rule (edge g407))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184709v6on2e0 : Universal (edge g408) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g408))).get ([a47] : List (PortOrder.Rule (edge g408))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg418 : Universal (edge g418) 17 :=
  ScoreSeed.by_scores ([g418p1, g418p0, g418p5] : List (Rule (edge g418))).get 17 5 8 (by decide) middle19

theorem pruned030184714v1on0 : Universal (PendantPivot.Forward (edge g417) roots030184714v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g417) roots030184714v1o g423 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184714v1on0e0)

theorem pruned030184714v1on1 : Universal (PendantPivot.Forward (edge g417) roots030184714v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g417) roots030184714v1o g424 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184714v1on1e0)

theorem fixed030184714v6on0e0 : Universal (edge g431) 28 :=
  LeafCertificates.relabel g431 g423 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed030184714v1on0e0) (by decide)

theorem fixed030184714v6on1e0 : Universal (edge g432) 30 :=
  LeafCertificates.relabel g432 g424 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184714v1on1e0) (by decide)

theorem fixed030184714v11on0e0 : Universal (edge g435) 28 :=
  LeafCertificates.relabel g435 g423 ([0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4]).get false (by decide) (by decide) (by exact @fixed030184714v1on0e0) (by decide)

theorem fixed030184714v11on1e0 : Universal (edge g436) 30 :=
  LeafCertificates.relabel g436 g424 ([0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 15]).get false (by decide) (by decide) (by exact @fixed030184714v1on1e0) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

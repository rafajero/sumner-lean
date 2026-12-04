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
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer07x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g24p6 : Rule (edge g24) :=
  labelled_rule g24 g30 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg30) (by exact @boundg14) (by decide) (by decide)

theorem pruned329254970v0in1 : Universal (PendantPivot.Forward (edge g39) roots329254970v0i 1) 28 :=
  PendantPivot.pruned_certificate (edge g39) roots329254970v0i g41 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed329254970v0in1e0)

def g58p7 : Rule (edge g58) :=
  labelled_rule g58 g64 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 0 (by exact @boundg64) (by exact @boundg14) (by decide) (by decide)

theorem boundg88 : Universal (edge g88) 20 :=
  combine_pieces g88 g89 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 2 (by exact @boundg89) (by exact @boundg55) (by decide) (by decide)

theorem boundg99 : Universal (edge g99) 20 :=
  combine_pieces g99 g89 g98 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @boundg89) (by exact @boundg98) (by decide) (by decide)

def g97p4 : Rule (edge g97) :=
  labelled_rule g97 g45 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 21 (by exact @boundg45) (by exact @boundg102) (by decide) (by decide)

def g97p9 : Rule (edge g97) :=
  labelled_rule g97 g45 g102 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 21 (by exact @boundg45) (by exact @boundg102) (by decide) (by decide)

theorem boundg107 : Universal (edge g107) 20 :=
  combine_pieces g107 g89 g106 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @boundg89) (by exact @boundg106) (by decide) (by decide)

theorem boundg112 : Universal (edge g112) 20 :=
  combine_pieces g112 g89 g111 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @boundg89) (by exact @boundg111) (by decide) (by decide)

theorem boundg117 : Universal (edge g117) 20 :=
  combine_pieces g117 g89 g116 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    20 8 (by exact @boundg89) (by exact @boundg116) (by decide) (by decide)

theorem boundg121 : Universal (edge g121) 20 :=
  combine_pieces g121 g89 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 3 (by exact @boundg89) (by exact @boundg22) (by decide) (by decide)

theorem pruned030184620v1on0 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g122 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184620v1on0e0)

theorem pruned030184620v1on1 : Universal (PendantPivot.Forward (edge g121) roots030184620v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g121) roots030184620v1o g123 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184620v1on1e0)

theorem boundg129 : Universal (edge g129) 17 :=
  combine_pieces g129 g130 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg130) (by exact @boundg55) (by decide) (by decide)

theorem pruned030184635v1on0 : Universal (PendantPivot.Forward (edge g129) roots030184635v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g129) roots030184635v1o g137 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184635v1on0e0)

theorem pruned030184635v1on1 : Universal (PendantPivot.Forward (edge g129) roots030184635v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g129) roots030184635v1o g144 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184635v1on1e0)

theorem pruned030184635v1on2 : Universal (PendantPivot.Forward (edge g129) roots030184635v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g129) roots030184635v1o g145 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184635v1on2e0)

theorem boundg147 : Universal (edge g147) 17 :=
  combine_pieces g147 g130 g98 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    17 5 (by exact @boundg130) (by exact @boundg98) (by decide) (by decide)

theorem boundg149 : Universal (edge g149) 21 :=
  combine_pieces g149 g102 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 1 (by exact @boundg102) (by exact @boundg19) (by decide) (by decide)

def g146p9 : Rule (edge g146) :=
  labelled_rule g146 g45 g150 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @boundg45) (by exact @boundg150) (by decide) (by decide)

theorem boundg154 : Universal (edge g154) 17 :=
  combine_pieces g154 g130 g22 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg130) (by exact @boundg22) (by decide) (by decide)

theorem fixed030184637v1on0e0 : Universal (edge g155) 28 :=
  LeafCertificates.relabel g155 g144 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184635v1on1e0) (by decide)

theorem fixed030184637v1on1e0 : Universal (edge g156) 30 :=
  LeafCertificates.relabel g156 g145 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184635v1on2e0) (by decide)

def g164p2 : Rule (edge g164) :=
  labelled_rule g164 g14 g166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg14) (by exact @boundg166) (by decide) (by decide)

theorem fixed030184648v1on0e0 : Universal (edge g167) 26 :=
  by_window ([g167p1, g167p9] : List (Rule (edge g167))).get 26 4 0 (by decide) (by decide)

theorem pruned030184648v6on1 : Universal (PendantPivot.Forward (edge g175) roots030184648v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g175) roots030184648v6o g177 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184648v6on1e0)

theorem pruned030184648v6on2 : Universal (PendantPivot.Forward (edge g175) roots030184648v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g175) roots030184648v6o g178 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184648v6on2e0)

theorem pruned030184650v1on0 : Universal (PendantPivot.Forward (edge g180) roots030184650v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g180) roots030184650v1o g181 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184650v1on0e0)

theorem pruned030184650v1on1 : Universal (PendantPivot.Forward (edge g180) roots030184650v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g180) roots030184650v1o g182 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184650v1on1e0)

theorem boundg184 : Universal (edge g184) 17 :=
  ScoreSeed.by_scores ([g184p1, g184p0, g184p2] : List (Rule (edge g184))).get 17 5 8 (by decide) middle8

def g189p2 : Rule (edge g189) :=
  labelled_rule g189 g19 g190 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 13 (by exact @boundg19) (by exact @boundg190) (by decide) (by decide)

theorem boundg196 : Universal (edge g196) 21 :=
  combine_pieces g196 g102 g22 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 3 (by exact @boundg102) (by exact @boundg22) (by decide) (by decide)

def g197p1 : Rule (edge g197) :=
  labelled_rule g197 g199 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @boundg199) (by exact @boundg14) (by decide) (by decide)

def g205p2 : Rule (edge g205) :=
  labelled_rule g205 g14 g206 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg206) (by decide) (by decide)

theorem boundg213 : Universal (edge g213) 21 :=
  combine_pieces g213 g102 g45 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 4 (by exact @boundg102) (by exact @boundg45) (by decide) (by decide)

theorem boundg214 : Universal (edge g214) 22 :=
  by_window ([g214p0] : List (Rule (edge g214))).get 22 0 11 (by decide) (by decide)

theorem fixed030184652v6on4e0 : Universal (edge g217) 34 :=
  PortOrder.by_crossing ([g217p0, g217p1] : List (Rule (edge g217))).get ([a20] : List (PortOrder.Rule (edge g217))).get 34 17 (by decide) (by decide) (by decide)

theorem fixed030184652v6on5e0 : Universal (edge g220) 36 :=
  PortOrder.by_crossing ([g220p0, g220p1] : List (Rule (edge g220))).get ([a21] : List (PortOrder.Rule (edge g220))).get 36 18 (by decide) (by decide) (by decide)

theorem pruned030184660v6on0 : Universal (PendantPivot.Forward (edge g233) roots030184660v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g233) roots030184660v6o g234 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184660v6on0e0)

theorem pruned030184660v6on1 : Universal (PendantPivot.Forward (edge g233) roots030184660v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g233) roots030184660v6o g235 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184660v6on1e0)

theorem boundg241 : Universal (edge g241) 20 :=
  by_window ([g241p1] : List (Rule (edge g241))).get 20 0 10 (by decide) (by decide)

theorem pruned030184666v1on0 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 0) 28 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g243 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184666v1on0e0)

theorem pruned030184666v1on1 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 1) 30 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g245 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184666v1on1e0)

theorem fixed030184668v1on1e0 : Universal (edge g265) 28 :=
  LeafCertificates.relabel g265 g243 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4]).get false (by decide) (by decide) (by exact @fixed030184666v1on0e0) (by decide)

theorem fixed030184668v1on2e0 : Universal (edge g266) 30 :=
  LeafCertificates.relabel g266 g245 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15]).get false (by decide) (by decide) (by exact @fixed030184666v1on1e0) (by decide)

theorem boundg273 : Universal (edge g273) 18 :=
  ScoreSeed.by_scores ([g273p6, g273p0] : List (Rule (edge g273))).get 18 6 9 (by decide) middle10

theorem fixed030184679v1on0e0 : Universal (edge g276) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g276))).get ([a29] : List (PortOrder.Rule (edge g276))).get 28 14 (by decide) (by decide) (by decide)

theorem fixed030184679v1on1e0 : Universal (edge g277) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge g277))).get ([a30] : List (PortOrder.Rule (edge g277))).get 30 15 (by decide) (by decide) (by decide)

def g278p1 : Rule (edge g278) :=
  labelled_rule g278 g280 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @boundg280) (by exact @boundg14) (by decide) (by decide)

def g284p1 : Rule (edge g284) :=
  labelled_rule g284 g286 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @boundg286) (by exact @boundg14) (by decide) (by decide)

theorem fixed030184681v1on0e0 : Universal (edge g294) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g294))).get ([a33] : List (PortOrder.Rule (edge g294))).get 26 13 (by decide) (by decide) (by decide)

theorem boundg299 : Universal (edge g299) 17 :=
  combine_pieces g299 g300 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 3 (by exact @boundg300) (by exact @boundg22) (by decide) (by decide)

theorem pruned030184681v6on0 : Universal (PendantPivot.Forward (edge g299) roots030184681v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g299) roots030184681v6o g304 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184681v6on0e0)

theorem pruned030184681v6on1 : Universal (PendantPivot.Forward (edge g299) roots030184681v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g299) roots030184681v6o g305 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184681v6on1e0)

theorem boundg307 : Universal (edge g307) 17 :=
  combine_pieces g307 g300 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4]).get
    17 5 (by exact @boundg300) (by exact @boundg98) (by decide) (by decide)

theorem boundg310 : Universal (edge g310) 19 :=
  combine_pieces g310 g311 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inl 10, .inl 11]).get
    19 4 (by exact @boundg311) (by exact @boundg45) (by decide) (by decide)

theorem boundg316 : Universal (edge g316) 18 :=
  combine_pieces g316 g317 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 3 (by exact @boundg317) (by exact @boundg22) (by decide) (by decide)

theorem boundg323 : Universal (edge g323) 18 :=
  combine_pieces g323 g317 g98 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4]).get
    18 5 (by exact @boundg317) (by exact @boundg98) (by decide) (by decide)

theorem boundg327 : Universal (edge g327) 20 :=
  LeafCertificates.relabel g327 g150 ([0, 1, 4, 8, 5, 6, 7, 2, 3, 9, 10, 11]).get false (by decide) (by decide) (by exact @boundg150) (by decide)

theorem boundg329 : Universal (edge g329) 18 :=
  combine_pieces g329 g317 g106 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 3, .inr 4, .inr 5]).get
    18 6 (by exact @boundg317) (by exact @boundg106) (by decide) (by decide)

theorem boundg332 : Universal (edge g332) 17 :=
  combine_pieces g332 g300 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg300) (by exact @boundg55) (by decide) (by decide)

theorem boundg334 : Universal (edge g334) 13 :=
  combine_pieces g334 g335 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3]).get
    12 4 (by exact @boundg335) (by exact @boundg45) (by decide) (by decide)

theorem fixed030184690v1on1e0 : Universal (edge g336) 28 :=
  LeafCertificates.relabel g336 g304 ([0, 1, 7, 8, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 9]).get false (by decide) (by decide) (by exact @fixed030184681v6on0e0) (by decide)

theorem fixed030184690v1on2e0 : Universal (edge g337) 30 :=
  LeafCertificates.relabel g337 g305 ([0, 1, 7, 8, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184681v6on1e0) (by decide)

theorem fixed030184690v6on1e0 : Universal (edge g341) 28 :=
  LeafCertificates.relabel g341 g304 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9]).get false (by decide) (by decide) (by exact @fixed030184681v6on0e0) (by decide)

theorem fixed030184690v6on2e0 : Universal (edge g342) 30 :=
  LeafCertificates.relabel g342 g305 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184681v6on1e0) (by decide)

theorem boundg345 : Universal (edge g345) 18 :=
  combine_pieces g345 g317 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @boundg317) (by exact @boundg55) (by decide) (by decide)

def g346p9 : Rule (edge g346) :=
  labelled_rule g346 g14 g347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @boundg14) (by exact @boundg347) (by decide) (by decide)

theorem boundg355 : Universal (edge g355) 17 :=
  ScoreSeed.by_scores ([g355p0, g355p1, g355p2] : List (Rule (edge g355))).get 17 5 8 (by decide) middle14

theorem fixed030184698v1on0e0 : Universal (edge g362) 26 :=
  by_window ([g362p1, g362p4] : List (Rule (edge g362))).get 26 3 0 (by decide) (by decide)

theorem pruned030184698v1on1 : Universal (PendantPivot.Forward (edge g354) roots030184698v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g354) roots030184698v1o g365 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184698v1on1e0)

theorem pruned030184698v1on2 : Universal (PendantPivot.Forward (edge g354) roots030184698v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g354) roots030184698v1o g366 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184698v1on2e0)

theorem boundg370 : Universal (edge g370) 20 :=
  combine_pieces g370 g150 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 1 (by exact @boundg150) (by exact @boundg19) (by decide) (by decide)

theorem fixed030184700v1on0e0 : Universal (edge g374) 28 :=
  LeafCertificates.relabel g374 g365 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184698v1on1e0) (by decide)

theorem fixed030184700v1on1e0 : Universal (edge g375) 30 :=
  LeafCertificates.relabel g375 g366 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184698v1on2e0) (by decide)

def g381p2 : Rule (edge g381) :=
  labelled_rule g381 g14 g384 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg384) (by decide) (by decide)

theorem fixed030184707v1on0e0 : Universal (edge g385) 26 :=
  by_window ([g385p1, g385p4] : List (Rule (edge g385))).get 26 2 0 (by decide) (by decide)

theorem pruned030184707v1on1 : Universal (PendantPivot.Forward (edge g378) roots030184707v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g378) roots030184707v1o g388 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184707v1on1e0)

theorem pruned030184707v1on2 : Universal (PendantPivot.Forward (edge g378) roots030184707v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g378) roots030184707v1o g389 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184707v1on2e0)

theorem fixed030184707v6on1e0 : Universal (edge g392) 28 :=
  LeafCertificates.relabel g392 g388 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed030184707v1on1e0) (by decide)

theorem fixed030184707v6on2e0 : Universal (edge g393) 30 :=
  LeafCertificates.relabel g393 g389 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed030184707v1on2e0) (by decide)

theorem fixed030184709v1on0e0 : Universal (edge g396) 28 :=
  LeafCertificates.relabel g396 g388 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @fixed030184707v1on1e0) (by decide)

theorem fixed030184709v1on1e0 : Universal (edge g397) 30 :=
  LeafCertificates.relabel g397 g389 ([0, 1, 2, 3, 14, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]).get false (by decide) (by decide) (by exact @fixed030184707v1on2e0) (by decide)

def g399p0 : Rule (edge g399) :=
  labelled_rule g399 g401 g14 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @boundg401) (by exact @boundg14) (by decide) (by decide)

def g399p2 : Rule (edge g399) :=
  labelled_rule g399 g14 g402 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg14) (by exact @boundg402) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

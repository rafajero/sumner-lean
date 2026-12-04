import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem pruned030184716v1on0 : Universal (PendantPivot.Forward (edge g439) roots030184716v1o 0) 26 :=
  PendantPivot.pruned_certificate (edge g439) roots030184716v1o g440 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184716v1on0e0)

theorem fixed030184716v1on1e0 : Universal (edge g441) 28 :=
  LeafCertificates.relabel g441 g423 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4]).get false (by decide) (by decide) (by exact @fixed030184714v1on0e0) (by decide)

theorem fixed030184716v1on2e0 : Universal (edge g442) 30 :=
  LeafCertificates.relabel g442 g424 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15]).get false (by decide) (by decide) (by exact @fixed030184714v1on1e0) (by decide)

def g448p5 : Rule (edge g448) :=
  labelled_rule g448 g19 g449 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 8 (by exact @boundg19) (by exact @boundg449) (by decide) (by decide)

theorem boundg451 : Universal (edge g451) 10 :=
  combine_pieces g451 g452 g453 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 5 (by exact @boundg452) (by exact @boundg453) (by decide) (by decide)

theorem pruned030184716v6on0 : Universal (PendantPivot.Forward (edge g444) roots030184716v6o 0) 28 :=
  PendantPivot.pruned_certificate (edge g444) roots030184716v6o g457 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed030184716v6on0e0)

theorem pruned030184716v6on1 : Universal (PendantPivot.Forward (edge g444) roots030184716v6o 1) 30 :=
  PendantPivot.pruned_certificate (edge g444) roots030184716v6o g458 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed030184716v6on1e0)

theorem fixed030184716v11on0e0 : Universal (edge g460) 28 :=
  LeafCertificates.relabel g460 g457 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 7, 8, 9]).get false (by decide) (by decide) (by exact @fixed030184716v6on0e0) (by decide)

theorem fixed030184716v11on1e0 : Universal (edge g461) 30 :=
  LeafCertificates.relabel g461 g458 ([0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 7, 8, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184716v6on1e0) (by decide)

def g464p9 : Rule (edge g464) :=
  labelled_rule g464 g19 g465 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0]).get
    1 12 (by exact @boundg19) (by exact @boundg465) (by decide) (by decide)

theorem fixed030184721v1on1e0 : Universal (edge g466) 28 :=
  LeafCertificates.relabel g466 g457 ([0, 1, 7, 8, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 9]).get false (by decide) (by decide) (by exact @fixed030184716v6on0e0) (by decide)

theorem fixed030184721v1on2e0 : Universal (edge g467) 30 :=
  LeafCertificates.relabel g467 g458 ([0, 1, 7, 8, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184716v6on1e0) (by decide)

theorem fixed030184721v6on1e0 : Universal (edge g470) 28 :=
  LeafCertificates.relabel g470 g457 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9]).get false (by decide) (by decide) (by exact @fixed030184716v6on0e0) (by decide)

theorem fixed030184721v6on2e0 : Universal (edge g471) 30 :=
  LeafCertificates.relabel g471 g458 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15]).get false (by decide) (by decide) (by exact @fixed030184716v6on1e0) (by decide)

def g476p5 : Rule (edge g476) :=
  labelled_rule g476 g55 g477 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 7 (by exact @boundg55) (by exact @boundg477) (by decide) (by decide)

def g476p4 : Rule (edge g476) :=
  labelled_rule g476 g14 g478 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg14) (by exact @boundg478) (by decide) (by decide)

theorem short030184721v11o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra030184721v11o j≤ext) :
    Universal (PendantPivot.Forward (edge g472) roots030184721v11o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v11on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v11on1 R ht (by omega)

theorem fixed030184722v1on0e0 : Universal (edge g484) 26 :=
  by_window ([g484p1, g484p4] : List (Rule (edge g484))).get 26 2 0 (by decide) (by decide)

theorem pruned030184722v1on1 : Universal (PendantPivot.Forward (edge g482) roots030184722v1o 1) 28 :=
  PendantPivot.pruned_certificate (edge g482) roots030184722v1o g487 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184722v1on1e0)

theorem pruned030184722v1on2 : Universal (PendantPivot.Forward (edge g482) roots030184722v1o 2) 30 :=
  PendantPivot.pruned_certificate (edge g482) roots030184722v1o g488 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184722v1on2e0)

theorem pruned030184722v6on1 : Universal (PendantPivot.Forward (edge g489) roots030184722v6o 1) 28 :=
  PendantPivot.pruned_certificate (edge g489) roots030184722v6o g491 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184722v6on1e0)

theorem pruned030184722v6on2 : Universal (PendantPivot.Forward (edge g489) roots030184722v6o 2) 30 :=
  PendantPivot.pruned_certificate (edge g489) roots030184722v6o g492 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184722v6on2e0)

theorem pruned030184722v11on1 : Universal (PendantPivot.Forward (edge g493) roots030184722v11o 1) 28 :=
  PendantPivot.pruned_certificate (edge g493) roots030184722v11o g495 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed030184722v11on1e0)

theorem pruned030184722v11on2 : Universal (PendantPivot.Forward (edge g493) roots030184722v11o 2) 30 :=
  PendantPivot.pruned_certificate (edge g493) roots030184722v11o g496 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed030184722v11on2e0)

theorem boundg502 : Universal (edge g502) 14 :=
  by_window ([g502p2, g502p0, g502p5] : List (Rule (edge g502))).get 14 0 7 (by decide) (by decide)

theorem fixed131402546v2on0e0 : Universal (edge g506) 26 :=
  by_window ([g506p2, g506p1] : List (Rule (edge g506))).get 26 5 0 (by decide) (by decide)

theorem pruned131402546v2on1 : Universal (PendantPivot.Forward (edge g498) roots131402546v2o 1) 28 :=
  PendantPivot.pruned_certificate (edge g498) roots131402546v2o g508 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed131402546v2on1e0)

theorem pruned131402546v2on2 : Universal (PendantPivot.Forward (edge g498) roots131402546v2o 2) 30 :=
  PendantPivot.pruned_certificate (edge g498) roots131402546v2o g510 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed131402546v2on2e0)

theorem fixed131402546v7on1e0 : Universal (edge g513) 28 :=
  LeafCertificates.relabel g513 g508 ([0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @fixed131402546v2on1e0) (by decide)

theorem fixed131402546v7on2e0 : Universal (edge g514) 30 :=
  LeafCertificates.relabel g514 g510 ([0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @fixed131402546v2on2e0) (by decide)

theorem boundg517 : Universal (edge g517) 15 :=
  ScoreSeed.by_scores ([g517p2, g517p1, g517p0, g517p7] : List (Rule (edge g517))).get 15 5 7 (by decide) middle23

theorem fixed131402666v2in0e0 : Universal (edge g525) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge g525))).get ([a58] : List (PortOrder.Rule (edge g525))).get 26 13 (by decide) (by decide) (by decide)

theorem fixed131402666v2in1e0 : Universal (edge g526) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge g526))).get ([a59] : List (PortOrder.Rule (edge g526))).get 28 14 (by decide) (by decide) (by decide)

theorem boundg531 : Universal (edge g531) 18 :=
  combine_pieces g531 g532 g55 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @boundg532) (by exact @boundg55) (by decide) (by decide)

theorem pruned131402672v2in0 : Universal (PendantPivot.Forward (edge g531) roots131402672v2i 0) 26 :=
  PendantPivot.pruned_certificate (edge g531) roots131402672v2i g536 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed131402672v2in0e0)

theorem pruned131402672v2in1 : Universal (PendantPivot.Forward (edge g531) roots131402672v2i 1) 28 :=
  PendantPivot.pruned_certificate (edge g531) roots131402672v2i g537 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed131402672v2in1e0)

theorem pruned131402672v2in2 : Universal (PendantPivot.Forward (edge g531) roots131402672v2i 2) 30 :=
  PendantPivot.pruned_certificate (edge g531) roots131402672v2i g538 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed131402672v2in2e0)

theorem boundg540 : Universal (edge g540) 18 :=
  combine_pieces g540 g532 g98 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @boundg532) (by exact @boundg98) (by decide) (by decide)

theorem boundg545 : Universal (edge g545) 20 :=
  combine_pieces g545 g546 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @boundg546) (by exact @boundg45) (by decide) (by decide)

theorem boundg550 : Universal (edge g550) 18 :=
  combine_pieces g550 g532 g106 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 6 (by exact @boundg532) (by exact @boundg106) (by decide) (by decide)

theorem pruned213639142v3on0 : Universal (PendantPivot.Forward (edge g553) roots213639142v3o 0) 26 :=
  PendantPivot.pruned_certificate (edge g553) roots213639142v3o g554 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([]).get) (by decide) (by decide) (by exact @fixed213639142v3on0e0)

theorem boundg568 : Universal (edge g568) 18 :=
  LeafCertificates.relabel g568 g532 ([0, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @boundg532) (by decide)

theorem boundg571 : Universal (edge g571) 18 :=
  combine_pieces g571 g572 g48 ([.inr 0, .inl 0, .inl 1, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 3, .inr 4]).get
    17 8 (by exact @boundg572) (by exact @boundg48) (by decide) (by decide)

def g578p1 : Rule (edge g578) :=
  labelled_rule g578 g580 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg580) (by exact @boundg14) (by decide) (by decide)

theorem boundg587 : Universal (edge g587) 20 :=
  combine_pieces g587 g572 g101 ([.inr 0, .inl 0, .inl 1, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 3, .inr 4, .inr 5]).get
    17 10 (by exact @boundg572) (by exact @boundg101) (by decide) (by decide)

theorem boundg588 : Universal (edge g588) 19 :=
  combine_pieces g588 g589 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @boundg589) (by exact @boundg57) (by decide) (by decide)

def g578p9 : Rule (edge g578) :=
  labelled_rule g578 g593 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @boundg593) (by exact @boundg14) (by decide) (by decide)

def g597p1 : Rule (edge g597) :=
  labelled_rule g597 g599 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @boundg599) (by exact @boundg14) (by decide) (by decide)

theorem boundg604 : Universal (edge g604) 22 :=
  combine_pieces g604 g572 g109 ([.inr 0, .inl 0, .inl 1, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 3, .inr 4, .inr 5, .inr 6]).get
    17 12 (by exact @boundg572) (by exact @boundg109) (by decide) (by decide)

theorem boundg605 : Universal (edge g605) 20 :=
  combine_pieces g605 g606 g57 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 8 (by exact @boundg606) (by exact @boundg57) (by decide) (by decide)

noncomputable def site224216168v1o : PendantPivot.Record :=
  ⟨"c16-224216168",g609,1,true,0,prunedExtra224216168v1o,fun r t extra h ok => by exact @case224216168v1o r t extra h ok⟩

theorem pruned224216634v1in1 : Universal (PendantPivot.Forward (edge g618) roots224216634v1i 1) 28 :=
  PendantPivot.pruned_certificate (edge g618) roots224216634v1i g623 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed224216634v1in1e0)

theorem pruned224216634v1in2 : Universal (PendantPivot.Forward (edge g618) roots224216634v1i 2) 30 :=
  PendantPivot.pruned_certificate (edge g618) roots224216634v1i g625 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed224216634v1in2e0)

theorem boundg630 : Universal (edge g630) 13 :=
  combine_pieces g630 g631 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8]).get
    13 4 (by exact @boundg631) (by exact @boundg45) (by decide) (by decide)

theorem boundg644 : Universal (edge g644) 15 :=
  ScoreSeed.by_scores ([g644p0, g644p1, g644p2, g644p3] : List (Rule (edge g644))).get 15 7 8 (by decide) middle35

def g672p8 : Rule (edge g672) :=
  labelled_rule g672 g673 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg673) (by exact @boundg45) (by decide) (by decide)

def g677p7 : Rule (edge g677) :=
  labelled_rule g677 g678 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg678) (by exact @boundg45) (by decide) (by decide)

def g681p7 : Rule (edge g681) :=
  labelled_rule g681 g678 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9]).get
    12 3 (by exact @boundg678) (by exact @boundg22) (by decide) (by decide)

def g684p7 : Rule (edge g684) :=
  labelled_rule g684 g678 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inl 9]).get
    12 2 (by exact @boundg678) (by exact @boundg55) (by decide) (by decide)

def g688p7 : Rule (edge g688) :=
  labelled_rule g688 g678 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg678) (by exact @boundg19) (by decide) (by decide)

def g690p8 : Rule (edge g690) :=
  labelled_rule g690 g691 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @boundg691) (by exact @boundg45) (by decide) (by decide)

def g694p8 : Rule (edge g694) :=
  labelled_rule g694 g691 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @boundg691) (by exact @boundg22) (by decide) (by decide)

def g697p8 : Rule (edge g697) :=
  labelled_rule g697 g691 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 2 (by exact @boundg691) (by exact @boundg55) (by decide) (by decide)

def g702p8 : Rule (edge g702) :=
  labelled_rule g702 g673 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @boundg673) (by exact @boundg55) (by decide) (by decide)

def g694p1 : Rule (edge g694) :=
  labelled_rule g694 g703 g106 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @boundg703) (by exact @boundg106) (by decide) (by decide)

def g704p8 : Rule (edge g704) :=
  labelled_rule g704 g705 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @boundg705) (by exact @boundg45) (by decide) (by decide)

def g708p8 : Rule (edge g708) :=
  labelled_rule g708 g705 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 3 (by exact @boundg705) (by exact @boundg22) (by decide) (by decide)

def g713p8 : Rule (edge g713) :=
  labelled_rule g713 g705 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 2 (by exact @boundg705) (by exact @boundg55) (by decide) (by decide)

def g717p8 : Rule (edge g717) :=
  labelled_rule g717 g705 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @boundg705) (by exact @boundg19) (by decide) (by decide)

def g720p7 : Rule (edge g720) :=
  labelled_rule g720 g723 g19 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @boundg723) (by exact @boundg19) (by decide) (by decide)

theorem boundg728 : Universal (edge g728) 14 :=
  combine_pieces g728 g729 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg729) (by exact @boundg55) (by decide) (by decide)

theorem boundg745 : Universal (edge g745) 14 :=
  ScoreSeed.by_scores ([g745p0, g745p2, g745p1] : List (Rule (edge g745))).get 14 6 7 (by decide) middle49

theorem boundg765 : Universal (edge g765) 20 :=
  by_window ([g765p6, g765p2, g765p1] : List (Rule (edge g765))).get 20 9 0 (by decide) (by decide)

theorem boundg772 : Universal (edge g772) 14 :=
  combine_pieces g772 g773 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8]).get
    14 2 (by exact @boundg773) (by exact @boundg55) (by decide) (by decide)

theorem boundg789 : Universal (edge g789) 10 :=
  combine_pieces g789 g452 g790 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 5 (by exact @boundg452) (by exact @boundg790) (by decide) (by decide)

def g788p2 : Rule (edge g788) :=
  labelled_rule g788 g794 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @boundg794) (by exact @boundg14) (by decide) (by decide)

theorem boundg804 : Universal (edge g804) 15 :=
  combine_pieces g804 g805 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    15 2 (by exact @boundg805) (by exact @boundg55) (by decide) (by decide)

theorem boundg809 : Universal (edge g809) 13 :=
  combine_pieces g809 g810 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @boundg810) (by exact @boundg55) (by decide) (by decide)

theorem boundg815 : Universal (edge g815) 7 :=
  LeafCertificates.relabel g815 g477 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @boundg477) (by decide)

theorem boundg820 : Universal (edge g820) 16 :=
  by_window ([g820p1, g820p0] : List (Rule (edge g820))).get 16 0 4 (by decide) (by decide)

theorem boundg823 : Universal (edge g823) 17 :=
  combine_pieces g823 g824 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg824) (by exact @boundg55) (by decide) (by decide)

def g827p7 : Rule (edge g827) :=
  labelled_rule g827 g830 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 4 (by exact @boundg830) (by exact @boundg45) (by decide) (by decide)

theorem boundg834 : Universal (edge g834) 8 :=
  LeafCertificates.relabel g834 g449 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg449) (by decide)

def g837p1 : Rule (edge g837) :=
  labelled_rule g837 g840 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @boundg840) (by exact @boundg55) (by decide) (by decide)

def g845p1 : Rule (edge g845) :=
  labelled_rule g845 g850 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 1 (by exact @boundg850) (by exact @boundg19) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

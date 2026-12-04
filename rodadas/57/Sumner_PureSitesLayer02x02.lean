import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g685p2 : Rule (edge g685) :=
  labelled_rule g685 g24 g386 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg24) (by exact @boundg386) (by decide) (by decide)

theorem boundg687 : Universal (edge g687) 15 :=
  combine_pieces g687 g382 g340 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 7 (by exact @boundg382) (by exact @boundg340) (by decide) (by decide)

theorem boundg688 : Universal (edge g688) 17 :=
  LeafCertificates.relabel g688 PortBatch.g237 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg237) (by decide)

theorem middle103 : PortOrder.Middle (edge g690) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g690) middle103grade 21 9 12 {8}
    [(7,8,false,0), (9,8,false,0), (10,8,false,0), (0,7,true,0), (13,7,false,0), (1,0,false,0), (2,1,true,0), (4,2,true,0), (3,2,false,0), (6,1,false,0), (5,2,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g690) (edge g13) middle103grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg691 : Universal (edge g691) 14 :=
  LeafCertificates.relabel g691 PortBatch.g239 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg239) (by decide)

theorem boundg692 : Universal (edge g692) 13 :=
  combine_pieces g692 g382 g352 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 5 (by exact @boundg382) (by exact @boundg352) (by decide) (by decide)

theorem middle104 : PortOrder.Middle (edge g696) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g696) middle104grade 19 7 9 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (12,6,true,0), (1,0,true,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (10,7,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g696) (edge g13) middle104grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def g698p2 : Rule (edge g698) :=
  labelled_rule g698 g24 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @boundg24) (by exact @boundg286) (by decide) (by decide)

theorem boundg700 : Universal (edge g700) 12 :=
  combine_pieces g700 g382 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg382) (by exact @boundg92) (by decide) (by decide)

theorem boundg701 : Universal (edge g701) 13 :=
  LeafCertificates.relabel g701 PortBatch.g244 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg244) (by decide)

theorem middle105 : PortOrder.Middle (edge g702) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g702) middle105grade 17 7 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (11,5,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (9,6,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g702) (edge g13) middle105grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg703 : Universal (edge g703) 10 :=
  LeafCertificates.relabel g703 PortBatch.g436 ([2, 1, 0, 8, 9, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg436) (by decide)

theorem boundg706 : Universal (edge g706) 6 :=
  LeafCertificates.relabel g706 PortPilot.g15 ([4, 1, 2, 3, 0, 5]).get true (by decide) (by decide) (by exact @PortPilot.boundg15) (by decide)

theorem boundg708 : Universal (edge g708) 5 :=
  LeafCertificates.relabel g708 g395 ([3, 1, 0, 2]).get false (by decide) (by decide) (by exact @boundg395) (by decide)

theorem boundg709 : Universal (edge g709) 24 :=
  LeafCertificates.relabel g709 PortBatch.g262 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg262) (by decide)

theorem middle106 : PortOrder.Middle (edge g710) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g710) middle106grade 23 8 12 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (12,8,false,0), (13,7,true,0), (14,0,false,0), (5,2,false,0), (6,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g710) (edge g13) middle106grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg712 : Universal (edge g712) 16 :=
  LeafCertificates.relabel g712 PortBatch.g261 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg261) (by decide)

theorem middle107 : PortOrder.Middle (edge g714) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g714) middle107grade 21 9 12 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (0,1,true,0), (13,0,true,0), (7,0,false,0), (8,7,true,0), (10,8,true,0), (9,8,false,0), (12,7,false,0), (11,8,true,0), (5,2,true,0), (6,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g714) (edge g13) middle107grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg717 : Universal (edge g717) 15 :=
  combine_pieces g717 g362 g340 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 7 (by exact @boundg362) (by exact @boundg340) (by decide) (by decide)

theorem middle108 : PortOrder.Middle (edge g719) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g719) middle108grade 20 8 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,6,true,0), (12,0,false,0), (5,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g719) (edge g13) middle108grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle109 : PortOrder.Middle (edge g723) 18 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g723) middle109grade 18 7 10 {6}
    [(5,6,false,0), (7,6,false,0), (0,5,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (10,5,false,0), (11,0,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g723) (edge g13) middle109grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg724 : Universal (edge g724) 11 :=
  combine_pieces g724 g11 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @boundg11) (by exact @boundg348) (by decide) (by decide)

def g722p1 : Rule (edge g722) :=
  labelled_rule g722 g361 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg361) (by exact @boundg3) (by decide) (by decide)

theorem middle110 : PortOrder.Middle (edge g726) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g726) middle110grade 9 4 4 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (5,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g726) (edge g13) middle110grade {2} ([0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg727 : Universal (edge g727) 5 :=
  LeafCertificates.relabel g727 g107 ([1, 2, 3, 4, 0]).get true (by decide) (by decide) (by exact @boundg107) (by decide)

theorem boundg728 : Universal (edge g728) 5 :=
  LeafCertificates.relabel g728 g383 ([1, 4, 2, 3, 0]).get false (by decide) (by decide) (by exact @boundg383) (by decide)

theorem boundg730 : Universal (edge g730) 9 :=
  LeafCertificates.relabel g730 PortBatch.g392 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg392) (by decide)

theorem middle111 : PortOrder.Middle (edge g732) 24 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g732) middle111grade 24 9 13 {2}
    [(1,2,true,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (7,1,true,0), (8,0,true,0), (13,8,true,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,0,false,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g732) (edge g13) middle111grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle112 : PortOrder.Middle (edge g736) 22 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g736) middle112grade 22 9 12 {2}
    [(1,2,false,0), (3,2,false,0), (0,1,true,0), (6,1,false,0), (13,0,true,0), (7,0,false,0), (8,7,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,7,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g736) (edge g13) middle112grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle113 : PortOrder.Middle (edge g739) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g739) middle113grade 21 9 11 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (12,0,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g739) (edge g13) middle113grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle114 : PortOrder.Middle (edge g742) 18 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g742) middle114grade 18 7 9 {5}
    [(0,5,false,0), (6,5,false,0), (1,0,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (10,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g742) (edge g13) middle114grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg745 : Universal (edge g745) 7 :=
  LeafCertificates.relabel g745 PortBatch.g254 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg254) (by decide)

theorem boundg746 : Universal (edge g746) 10 :=
  LeafCertificates.relabel g746 PortBatch.g250 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg250) (by decide)

theorem middle115 : PortOrder.Middle (edge g747) 23 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g747) middle115grade 23 8 12 {9}
    [(8,9,true,0), (11,9,false,0), (12,9,false,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (13,9,false,0), (7,1,true,0), (14,0,false,0), (5,2,false,0), (6,2,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g747) (edge g13) middle115grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle116 : PortOrder.Middle (edge g749) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g749) middle116grade 22 9 11 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (3,2,true,0), (6,1,true,0), (4,2,false,0), (5,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g749) (edge g13) middle116grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle117 : PortOrder.Middle (edge g752) 19 7 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g752) middle117grade 19 7 9 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g752) (edge g13) middle117grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg753 : Universal (edge g753) 12 :=
  LeafCertificates.relabel g753 PortBatch.g461 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg461) (by decide)

theorem middle118 : PortOrder.Middle (edge g757) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g757) middle118grade 17 5 8 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (1,0,true,0), (10,6,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g757) (edge g13) middle118grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg758 : Universal (edge g758) 11 :=
  LeafCertificates.relabel g758 PortBatch.g475 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg475) (by decide)

theorem boundg760 : Universal (edge g760) 9 :=
  LeafCertificates.relabel g760 PortBatch.g376 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg376) (by decide)

theorem boundg764 : Universal (edge g764) 7 :=
  LeafCertificates.relabel g764 g311 ([1, 0, 4, 5, 2, 3]).get true (by decide) (by decide) (by exact @boundg311) (by decide)

theorem boundg765 : Universal (edge g765) 13 :=
  LeafCertificates.relabel g765 PortBatch.g481 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg481) (by decide)

theorem middle119 : PortOrder.Middle (edge g768) 22 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g768) middle119grade 22 7 11 {9}
    [(8,9,true,0), (11,9,false,0), (0,8,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (14,8,true,0), (7,1,true,0), (12,9,false,0), (13,9,false,0), (5,2,false,0), (6,2,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g768) (edge g13) middle119grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg770 : Universal (edge g770) 16 :=
  LeafCertificates.relabel g770 PortBatch.g260 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg260) (by decide)

theorem middle120 : PortOrder.Middle (edge g771) 21 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g771) middle120grade 21 7 11 {8}
    [(7,8,true,0), (10,8,false,0), (0,7,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (11,8,false,0), (13,7,true,0), (12,8,false,0), (5,2,false,0), (6,2,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g771) (edge g13) middle120grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg774 : Universal (edge g774) 5 :=
  LeafCertificates.relabel g774 g131 ([3, 4, 2, 0, 1]).get true (by decide) (by decide) (by exact @boundg131) (by decide)

theorem boundg775 : Universal (edge g775) 9 :=
  LeafCertificates.relabel g775 PortBatch.g232 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg232) (by decide)

theorem boundg779 : Universal (edge g779) 4 :=
  LeafCertificates.relabel g779 PortPilot.g63 ([0, 3, 1, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg63) (by decide)

theorem boundg780 : Universal (edge g780) 8 :=
  LeafCertificates.relabel g780 PortBatch.g394 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg394) (by decide)

theorem boundg781 : Universal (edge g781) 24 :=
  LeafCertificates.relabel g781 PortBatch.g276 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg276) (by decide)

theorem middle121 : PortOrder.Middle (edge g782) 24 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g782) middle121grade 24 9 12 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (7,0,true,0), (14,0,false,0), (8,7,false,0), (9,8,true,0), (13,7,true,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g782) (edge g13) middle121grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg784 : Universal (edge g784) 16 :=
  LeafCertificates.relabel g784 PortBatch.g275 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg275) (by decide)

theorem middle122 : PortOrder.Middle (edge g786) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g786) middle122grade 22 8 11 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (12,6,true,0), (13,0,false,0), (4,2,false,0), (5,2,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g786) (edge g13) middle122grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg787 : Universal (edge g787) 14 :=
  LeafCertificates.relabel g787 PortBatch.g264 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg264) (by decide)

theorem boundg789 : Universal (edge g789) 7 :=
  LeafCertificates.relabel g789 g340 ([1, 0, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg340) (by decide)

theorem middle123 : PortOrder.Middle (edge g794) 11 4 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge g794) middle123grade 11 4 5 {0}
    [(1,0,true,0), (5,0,true,0), (2,1,false,0), (3,2,true,0), (6,5,true,0), (7,0,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g794) (edge g13) middle123grade {0} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg796 : Universal (edge g796) 7 :=
  LeafCertificates.relabel g796 PortPilot.g68 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortPilot.boundg68) (by decide)

theorem middle124 : PortOrder.Middle (edge g797) 9 4 4 := by
  intro R ht deg
  apply ScoreSeed.run (edge g797) middle124grade 9 4 4 {0}
    [(1,0,true,0), (4,0,true,0), (2,1,false,0), (3,2,true,0), (5,4,true,0), (6,0,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g797) (edge g13) middle124grade {0} ([0, 0, 0, 0, 0, 0, 0]).get
    1 4 4 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg799 : Universal (edge g799) 6 :=
  LeafCertificates.relabel g799 PortPilot.g70 ([1, 4, 5, 0, 3, 2]).get false (by decide) (by decide) (by exact @PortPilot.boundg70) (by decide)

theorem boundg800 : Universal (edge g800) 5 :=
  LeafCertificates.relabel g800 g325 ([3, 0, 1, 2, 4]).get true (by decide) (by decide) (by exact @boundg325) (by decide)

theorem middle125 : PortOrder.Middle (edge g801) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g801) middle125grade 20 8 10 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (11,5,true,0), (12,0,false,0), (4,2,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g801) (edge g13) middle125grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg802 : Universal (edge g802) 12 :=
  LeafCertificates.relabel g802 PortBatch.g220 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg220) (by decide)

theorem middle126 : PortOrder.Middle (edge g805) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g805) middle126grade 17 7 8 {5}
    [(4,5,true,0), (7,5,false,0), (8,5,false,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (9,5,false,0), (10,4,true,0), (11,0,false,0), (6,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g805) (edge g13) middle126grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg809 : Universal (edge g809) 12 :=
  LeafCertificates.relabel g809 PortBatch.g156 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg156) (by decide)

theorem middle127 : PortOrder.Middle (edge g815) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g815) middle127grade 23 8 11 {2}
    [(1,2,true,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (7,1,true,0), (14,8,true,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g815) (edge g13) middle127grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg818 : Universal (edge g818) 16 :=
  LeafCertificates.relabel g818 PortBatch.g274 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg274) (by decide)

def g821p2 : Rule (edge g821) :=
  labelled_rule g821 g26 g286 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @boundg26) (by exact @boundg286) (by decide) (by decide)

theorem boundg823 : Universal (edge g823) 15 :=
  LeafCertificates.relabel g823 PortBatch.g278 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @PortBatch.boundg278) (by decide)

theorem boundg824 : Universal (edge g824) 24 :=
  LeafCertificates.relabel g824 PortBatch.g301 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg301) (by decide)

theorem middle128 : PortOrder.Middle (edge g826) 24 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g826) middle128grade 24 10 15 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (4,2,true,0), (5,2,true,0), (13,0,true,0), (14,0,true,0), (6,2,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g826) (edge g13) middle128grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg829 : Universal (edge g829) 9 :=
  LeafCertificates.relabel g829 PortBatch.g504 ([2, 1, 0, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg504) (by decide)

def g828p2 : Rule (edge g828) :=
  labelled_rule g828 g6 g340 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @boundg6) (by exact @boundg340) (by decide) (by decide)

theorem boundg830 : Universal (edge g830) 12 :=
  LeafCertificates.relabel g830 PortBatch.g371 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg371) (by decide)

theorem boundg832 : Universal (edge g832) 13 :=
  LeafCertificates.relabel g832 PortBatch.g890 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @PortBatch.boundg890) (by decide)

theorem boundg833 : Universal (edge g833) 21 :=
  LeafCertificates.relabel g833 PortBatch.g368 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg368) (by decide)

theorem boundg835 : Universal (edge g835) 14 :=
  LeafCertificates.relabel g835 PortBatch.g381 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg381) (by decide)

theorem middle129 : PortOrder.Middle (edge g836) 24 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g836) middle129grade 24 9 12 {2}
    [(1,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (6,2,false,0), (7,1,true,0), (13,0,false,0), (14,0,false,0), (12,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g836) (edge g13) middle129grade {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg839 : Universal (edge g839) 10 :=
  LeafCertificates.relabel g839 PortBatch.g298 ([0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg298) (by decide)

theorem middle130 : PortOrder.Middle (edge g840) 22 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g840) middle130grade 22 8 12 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (12,0,false,0), (3,2,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (4,2,false,0), (5,2,false,0), (13,0,false,0), (11,8,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g840) (edge g13) middle130grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg842 : Universal (edge g842) 12 :=
  LeafCertificates.relabel g842 PortBatch.g382 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg382) (by decide)

theorem middle131 : PortOrder.Middle (edge g844) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g844) middle131grade 20 8 10 {0}
    [(1,0,true,0), (6,0,true,0), (11,0,false,0), (5,1,true,0), (2,1,false,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (10,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g844) (edge g13) middle131grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg845 : Universal (edge g845) 11 :=
  LeafCertificates.relabel g845 PortBatch.g339 ([1, 0, 8, 9, 2, 4, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg339) (by decide)

theorem boundg847 : Universal (edge g847) 11 :=
  LeafCertificates.relabel g847 PortBatch.g390 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg390) (by decide)

theorem middle132 : PortOrder.Middle (edge g848) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g848) middle132grade 17 6 8 {0}
    [(1,0,true,0), (5,0,true,0), (10,0,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (4,1,true,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g848) (edge g13) middle132grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg849 : Universal (edge g849) 9 :=
  LeafCertificates.relabel g849 g276 ([1, 0, 8, 2, 4, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg276) (by decide)

theorem middle133 : PortOrder.Middle (edge g851) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g851) middle133grade 15 4 7 {5}
    [(4,5,true,0), (6,5,true,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (7,5,true,0), (9,0,false,0), (2,1,false,0), (10,0,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g851) (edge g13) middle133grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg852 : Universal (edge g852) 8 :=
  LeafCertificates.relabel g852 g284 ([1, 0, 2, 4, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg284) (by decide)

theorem boundg854 : Universal (edge g854) 7 :=
  LeafCertificates.relabel g854 PortBatch.g333 ([0, 1, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @PortBatch.boundg333) (by decide)

theorem middle134 : PortOrder.Middle (edge g855) 13 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g855) middle134grade 13 3 6 {4}
    [(3,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,true,0), (5,4,true,0), (6,4,true,0), (8,0,false,0), (9,0,false,0), (7,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g855) (edge g13) middle134grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg860 : Universal (edge g860) 7 :=
  LeafCertificates.relabel g860 g348 ([1, 0, 5, 2, 3, 4]).get false (by decide) (by decide) (by exact @boundg348) (by decide)

theorem boundg862 : Universal (edge g862) 6 :=
  LeafCertificates.relabel g862 g176 ([5, 4, 0, 1, 2, 3]).get false (by decide) (by decide) (by exact @boundg176) (by decide)

theorem middle135 : PortOrder.Middle (edge g863) 15 4 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g863) middle135grade 15 4 7 {0}
    [(4,0,true,0), (5,4,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,false,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g863) (edge g13) middle135grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg865 : Universal (edge g865) 13 :=
  LeafCertificates.relabel g865 PortBatch.g438 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg438) (by decide)

theorem middle136 : PortOrder.Middle (edge g866) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g866) middle136grade 18 6 9 {0}
    [(1,0,true,0), (5,0,true,0), (10,0,false,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g866) (edge g13) middle136grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg867 : Universal (edge g867) 10 :=
  LeafCertificates.relabel g867 g321 ([3, 1, 0, 2, 5, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg321) (by decide)

theorem middle137 : PortOrder.Middle (edge g868) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g868) middle137grade 26 10 14 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (13,0,false,0), (3,2,false,0), (4,2,false,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (5,2,false,0), (6,2,false,0), (14,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g868) (edge g13) middle137grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg869 : Universal (edge g869) 15 :=
  LeafCertificates.relabel g869 PortBatch.g292 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg292) (by decide)

theorem middle138 : PortOrder.Middle (edge g871) 23 7 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g871) middle138grade 23 7 12 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (9,8,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (14,0,false,0), (7,1,true,0), (13,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g871) (edge g13) middle138grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg873 : Universal (edge g873) 13 :=
  LeafCertificates.relabel g873 PortBatch.g299 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg299) (by decide)

theorem boundg877 : Universal (edge g877) 8 :=
  LeafCertificates.relabel g877 g213 ([6, 1, 2, 3, 4, 5, 0]).get true (by decide) (by decide) (by exact @boundg213) (by decide)

theorem middle139 : PortOrder.Middle (edge g878) 21 7 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g878) middle139grade 21 7 11 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,false,0), (6,1,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g878) (edge g13) middle139grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle140 : PortOrder.Middle (edge g882) 19 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g882) middle140grade 19 7 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (7,6,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (5,1,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g882) (edge g13) middle140grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle141 : PortOrder.Middle (edge g885) 17 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g885) middle141grade 17 6 9 {1}
    [(0,1,false,0), (5,0,true,0), (6,5,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (2,1,false,0), (3,2,false,0), (11,0,false,0), (4,1,true,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g885) (edge g13) middle141grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg886 : Universal (edge g886) 10 :=
  LeafCertificates.relabel g886 PortBatch.g329 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg329) (by decide)

theorem middle142 : PortOrder.Middle (edge g888) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g888) middle142grade 16 6 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (3,1,true,0), (2,1,false,0), (10,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g888) (edge g13) middle142grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg889 : Universal (edge g889) 9 :=
  LeafCertificates.relabel g889 PortBatch.g335 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg335) (by decide)

theorem boundg890 : Universal (edge g890) 10 :=
  LeafCertificates.relabel g890 PortPilot.g96 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg96) (by decide)

def g888p2 : Rule (edge g888) :=
  labelled_rule g888 g3 g275 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @boundg3) (by exact @boundg275) (by decide) (by decide)

theorem middle143 : PortOrder.Middle (edge g891) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g891) middle143grade 16 6 8 {5}
    [(4,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (0,4,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (10,0,false,0), (9,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g891) (edge g13) middle143grade {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg893 : Universal (edge g893) 10 :=
  LeafCertificates.relabel g893 PortPilot.g103 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortPilot.boundg103) (by decide)

theorem middle144 : PortOrder.Middle (edge g894) 14 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge g894) middle144grade 14 5 7 {4}
    [(3,4,true,0), (5,4,true,0), (6,4,true,0), (0,3,false,0), (1,0,true,0), (2,1,false,0), (7,4,true,0), (9,0,false,0), (8,4,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g894) (edge g13) middle144grade {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg895 : Universal (edge g895) 9 :=
  LeafCertificates.relabel g895 PortPilot.g99 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortPilot.boundg99) (by decide)

theorem boundg896 : Universal (edge g896) 8 :=
  LeafCertificates.relabel g896 PortBatch.g631 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg631) (by decide)

theorem boundg897 : Universal (edge g897) 13 :=
  LeafCertificates.relabel g897 PortBatch.g362 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @PortBatch.boundg362) (by decide)

theorem middle145 : PortOrder.Middle (edge g898) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g898) middle145grade 18 6 9 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g898) (edge g13) middle145grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg899 : Universal (edge g899) 10 :=
  LeafCertificates.relabel g899 PortBatch.g714 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @PortBatch.boundg714) (by decide)

theorem middle146 : PortOrder.Middle (edge g900) 20 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g900) middle146grade 20 6 10 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (12,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g900) (edge g13) middle146grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg902 : Universal (edge g902) 10 :=
  LeafCertificates.relabel g902 PortBatch.g375 ([0, 1, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg375) (by decide)

theorem boundg903 : Universal (edge g903) 24 :=
  LeafCertificates.relabel g903 PortBatch.g385 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg385) (by decide)

theorem middle147 : PortOrder.Middle (edge g904) 24 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g904) middle147grade 24 8 13 {8}
    [(7,8,true,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (1,0,true,0), (13,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (14,0,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g904) (edge g13) middle147grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg907 : Universal (edge g907) 21 :=
  LeafCertificates.relabel g907 PortBatch.g447 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg447) (by decide)

theorem boundg908 : Universal (edge g908) 17 :=
  LeafCertificates.relabel g908 PortBatch.g380 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg380) (by decide)

theorem middle148 : PortOrder.Middle (edge g910) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g910) middle148grade 24 10 14 {0}
    [(1,0,false,0), (8,0,false,0), (2,1,true,0), (7,1,false,0), (9,8,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (11,9,true,0), (10,9,false,0), (6,2,true,0), (12,9,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g910) (edge g13) middle148grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle149 : PortOrder.Middle (edge g914) 22 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g914) middle149grade 22 9 13 {0}
    [(1,0,false,0), (7,0,false,0), (2,1,true,0), (6,1,false,0), (8,7,true,0), (3,2,true,0), (4,2,true,0), (10,8,true,0), (9,8,false,0), (5,2,true,0), (11,8,true,0), (12,0,true,0), (13,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g914) (edge g13) middle149grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle150 : PortOrder.Middle (edge g917) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g917) middle150grade 20 8 10 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,false,0), (5,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (12,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g917) (edge g13) middle150grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg920 : Universal (edge g920) 11 :=
  LeafCertificates.relabel g920 PortBatch.g349 ([2, 1, 0, 5, 6, 7, 3, 4]).get false (by decide) (by decide) (by exact @PortBatch.boundg349) (by decide)

theorem boundg922 : Universal (edge g922) 9 :=
  LeafCertificates.relabel g922 PortBatch.g89 ([1, 0, 8, 2, 4, 3, 5, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg89) (by decide)

theorem boundg924 : Universal (edge g924) 8 :=
  LeafCertificates.relabel g924 PortBatch.g98 ([0, 7, 1, 3, 2, 4, 5, 6]).get false (by decide) (by decide) (by exact @PortBatch.boundg98) (by decide)

theorem middle151 : PortOrder.Middle (edge g932) 18 6 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g932) middle151grade 18 6 9 {6}
    [(5,6,true,0), (8,6,false,0), (9,6,false,0), (0,5,false,0), (1,0,true,0), (10,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (7,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g932) (edge g13) middle151grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg933 : Universal (edge g933) 10 :=
  LeafCertificates.relabel g933 g394 ([3, 1, 0, 2, 5, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg394) (by decide)

theorem middle152 : PortOrder.Middle (edge g938) 12 3 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge g938) middle152grade 12 3 6 {0}
    [(2,0,true,0), (3,2,false,0), (4,3,true,0), (7,0,false,0), (8,0,false,0), (5,3,false,0), (6,3,false,0), (1,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g938) (edge g13) middle152grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg940 : Universal (edge g940) 9 :=
  combine_pieces g940 g352 g352 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    5 5 (by exact @boundg352) (by exact @boundg352) (by decide) (by decide)

theorem boundg942 : Universal (edge g942) 5 :=
  LeafCertificates.relabel g942 PortBatch.g350 ([4, 2, 1, 3, 0]).get true (by decide) (by decide) (by exact @PortBatch.boundg350) (by decide)

theorem boundg945 : Universal (edge g945) 4 :=
  LeafCertificates.relabel g945 g102 ([0, 2, 1, 3]).get true (by decide) (by decide) (by exact @boundg102) (by decide)

theorem middle153 : PortOrder.Middle (edge g947) 23 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g947) middle153grade 23 10 15 {9}
    [(8,9,false,0), (10,9,false,0), (11,9,false,0), (0,8,true,0), (1,0,false,0), (2,1,true,0), (7,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (14,0,true,0), (12,9,true,0), (13,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g947) (edge g13) middle153grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle154 : PortOrder.Middle (edge g951) 20 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g951) middle154grade 20 9 13 {8}
    [(7,8,false,0), (9,8,false,0), (10,8,false,0), (0,7,true,0), (1,0,false,0), (2,1,true,0), (6,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g951) (edge g13) middle154grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle155 : PortOrder.Middle (edge g955) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g955) middle155grade 18 8 11 {7}
    [(6,7,false,0), (8,7,false,0), (9,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (5,1,false,0), (3,2,true,0), (4,2,true,0), (12,0,true,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g955) (edge g13) middle155grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle156 : PortOrder.Middle (edge g958) 17 5 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge g958) middle156grade 17 5 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (9,6,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (11,0,false,0), (10,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g958) (edge g13) middle156grade {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg960 : Universal (edge g960) 15 :=
  LeafCertificates.relabel g960 PortBatch.g418 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg418) (by decide)

theorem middle157 : PortOrder.Middle (edge g961) 19 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g961) middle157grade 19 5 9 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (10,7,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (12,0,false,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g961) (edge g13) middle157grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg963 : Universal (edge g963) 24 :=
  LeafCertificates.relabel g963 PortBatch.g454 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg454) (by decide)

theorem middle158 : PortOrder.Middle (edge g965) 24 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge g965) middle158grade 24 10 15 {8}
    [(7,8,false,0), (10,8,true,0), (9,8,false,0), (0,7,true,0), (13,0,true,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (14,0,true,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g965) (edge g13) middle158grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg968 : Universal (edge g968) 9 :=
  LeafCertificates.relabel g968 PortBatch.g290 ([5, 1, 0, 2, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg290) (by decide)

theorem boundg969 : Universal (edge g969) 22 :=
  LeafCertificates.relabel g969 PortBatch.g484 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @PortBatch.boundg484) (by decide)

theorem boundg971 : Universal (edge g971) 9 :=
  LeafCertificates.relabel g971 PortBatch.g425 ([0, 5, 2, 6, 1, 3, 4]).get true (by decide) (by decide) (by exact @PortBatch.boundg425) (by decide)

theorem boundg972 : Universal (edge g972) 17 :=
  LeafCertificates.relabel g972 PortBatch.g452 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg452) (by decide)

theorem middle159 : PortOrder.Middle (edge g973) 25 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g973) middle159grade 25 9 13 {1}
    [(0,1,false,0), (2,1,false,0), (8,0,true,0), (13,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (9,8,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,0,false,0), (7,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g973) (edge g13) middle159grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle160 : PortOrder.Middle (edge g977) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g977) middle160grade 23 9 12 {1}
    [(0,1,false,0), (2,1,false,0), (7,0,true,0), (12,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (8,7,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (13,0,false,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g977) (edge g13) middle160grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg980 : Universal (edge g980) 11 :=
  LeafCertificates.relabel g980 PortBatch.g775 ([5, 0, 1, 2, 3, 4, 6, 7]).get false (by decide) (by decide) (by exact @PortBatch.boundg775) (by decide)

theorem middle161 : PortOrder.Middle (edge g981) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g981) middle161grade 20 8 10 {1}
    [(0,1,false,0), (2,1,false,0), (6,0,true,0), (11,0,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (12,0,false,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g981) (edge g13) middle161grade {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg995 : Universal (edge g995) 4 :=
  LeafCertificates.relabel g995 PortPilot.g25 ([2, 1, 0, 3]).get false (by decide) (by decide) (by exact @PortPilot.boundg25) (by decide)

theorem middle162 : PortOrder.Middle (edge g997) 18 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge g997) middle162grade 18 8 11 {0}
    [(1,0,false,0), (5,0,false,0), (2,1,true,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (10,0,true,0), (11,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g997) (edge g13) middle162grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle163 : PortOrder.Middle (edge g1005) 21 9 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1005) middle163grade 21 9 13 {0}
    [(1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (11,0,true,0), (12,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1005) (edge g13) middle163grade {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 13 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle164 : PortOrder.Middle (edge g1007) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1007) middle164grade 24 8 12 {9}
    [(8,9,true,0), (11,9,false,0), (12,9,false,0), (13,9,false,0), (0,8,false,0), (1,0,true,0), (7,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (14,0,false,0), (10,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1007) (edge g13) middle164grade {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem middle165 : PortOrder.Middle (edge g1010) 21 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1010) middle165grade 21 7 10 {8}
    [(7,8,true,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (0,7,false,0), (1,0,true,0), (6,1,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,0,false,0), (9,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1010) (edge g13) middle165grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1013 : Universal (edge g1013) 14 :=
  LeafCertificates.relabel g1013 PortBatch.g456 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @PortBatch.boundg456) (by decide)

theorem middle166 : PortOrder.Middle (edge g1014) 19 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1014) middle166grade 19 5 9 {7}
    [(6,7,true,0), (9,7,false,0), (10,7,false,0), (0,6,false,0), (1,0,true,0), (11,7,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (12,0,false,0), (8,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1014) (edge g13) middle166grade {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem boundg1016 : Universal (edge g1016) 13 :=
  LeafCertificates.relabel g1016 PortBatch.g485 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @PortBatch.boundg485) (by decide)

theorem boundg1017 : Universal (edge g1017) 15 :=
  LeafCertificates.relabel g1017 PortBatch.g490 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @PortBatch.boundg490) (by decide)

theorem middle167 : PortOrder.Middle (edge g1019) 24 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge g1019) middle167grade 24 9 14 {8}
    [(7,8,true,0), (9,8,false,0), (0,7,false,0), (1,0,true,0), (14,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (10,8,false,0), (6,1,true,0), (13,0,false,0), (11,8,true,0), (12,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge g1019) (edge g13) middle167grade {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @boundg13) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites

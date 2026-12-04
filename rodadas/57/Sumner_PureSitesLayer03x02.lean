import Sumner_LeafCertificates
import Sumner_PureSites04
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x03
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer02x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385228v6 : LeafCertificates.Entry :=
  ⟨"c16-028385228",PortBatch.entry028385228.tree,6,false,7,LeafCertificates.tail PortBatch.entry028385228.tree 6 false g457 23 7
    (by exact @PortBatch.case028385228) (by exact @boundg457) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g676p2 : Rule (edge g676) :=
  labelled_rule g676 g24 g678 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 13 (by exact @boundg24) (by exact @boundg678) (by decide) (by decide)

def g676p1 : Rule (edge g676) :=
  labelled_rule g676 g679 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg679) (by exact @boundg3) (by decide) (by decide)

theorem boundg681 : Universal (edge g681) 15 :=
  combine_pieces g681 g501 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 7 (by exact @boundg501) (by exact @boundg340) (by decide) (by decide)

theorem boundg682 : Universal (edge g682) 24 :=
  LeafCertificates.relabel g682 g675 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg675) (by decide)

theorem boundg683 : Universal (edge g683) 23 :=
  LeafCertificates.relabel g683 g457 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg457) (by decide)

def g685p1 : Rule (edge g685) :=
  labelled_rule g685 g687 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 1 (by exact @boundg687) (by exact @boundg13) (by decide) (by decide)

def g685p0 : Rule (edge g685) :=
  labelled_rule g685 g3 g688 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @boundg3) (by exact @boundg688) (by decide) (by decide)

def g689p0 : Rule (edge g689) :=
  labelled_rule g689 g3 g691 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @boundg3) (by exact @boundg691) (by decide) (by decide)

def g689p1 : Rule (edge g689) :=
  labelled_rule g689 g692 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 1 (by exact @boundg692) (by exact @boundg13) (by decide) (by decide)

theorem boundg695 : Universal (edge g695) 8 :=
  LeafCertificates.relabel g695 g485 ([2, 3, 4, 5, 6, 7, 1, 0]).get false (by decide) (by decide) (by exact @boundg485) (by decide)

def g694p2 : Rule (edge g694) :=
  labelled_rule g694 g24 g545 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @boundg24) (by exact @boundg545) (by decide) (by decide)

theorem boundg699 : Universal (edge g699) 7 :=
  LeafCertificates.relabel g699 g612 ([2, 3, 4, 5, 6, 1, 0]).get false (by decide) (by decide) (by exact @boundg612) (by decide)

def g696p1 : Rule (edge g696) :=
  labelled_rule g696 g700 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inr (.inl 0), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 1 (by exact @boundg700) (by exact @boundg13) (by decide) (by decide)

def g696p0 : Rule (edge g696) :=
  labelled_rule g696 g3 g701 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @boundg3) (by exact @boundg701) (by decide) (by decide)

def g702p5 : Rule (edge g702) :=
  labelled_rule g702 g703 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 0)]).get
    10 1 (by exact @boundg703) (by exact @boundg13) (by decide) (by decide)

def g705p0 : Rule (edge g705) :=
  labelled_rule g705 g3 g706 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @boundg3) (by exact @boundg706) (by decide) (by decide)

def g705p2 : Rule (edge g705) :=
  labelled_rule g705 g24 g557 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @boundg24) (by exact @boundg557) (by decide) (by decide)

theorem boundg707 : Universal (edge g707) 12 :=
  combine_pieces g707 g532 g708 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 5 (by exact @boundg532) (by exact @boundg708) (by decide) (by decide)

def g702p1 : Rule (edge g702) :=
  labelled_rule g702 g700 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg700) (by exact @boundg3) (by decide) (by decide)

noncomputable def site028385229v3 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385229.tree 3 true g709 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg709) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385229v4 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,4,true,8,LeafCertificates.tail PortBatch.entry028385229.tree 4 true g709 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg709) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385229v5 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,5,false,8,LeafCertificates.tail PortBatch.entry028385229.tree 5 false g564 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg564) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385229v6 : LeafCertificates.Entry :=
  ⟨"c16-028385229",PortBatch.entry028385229.tree,6,false,8,LeafCertificates.tail PortBatch.entry028385229.tree 6 false g564 24 8
    (by exact @PortBatch.case028385229) (by exact @boundg564) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg711 : Universal (edge g711) 13 :=
  combine_pieces g711 g405 g24 ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg405) (by exact @boundg24) (by decide) (by decide)

def g710p1 : Rule (edge g710) :=
  labelled_rule g710 g712 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg712) (by exact @boundg3) (by decide) (by decide)

theorem boundg715 : Universal (edge g715) 13 :=
  combine_pieces g715 g509 g348 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 7 (by exact @boundg509) (by exact @boundg348) (by decide) (by decide)

theorem boundg716 : Universal (edge g716) 13 :=
  combine_pieces g716 g501 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7]).get
    11 5 (by exact @boundg501) (by exact @boundg352) (by decide) (by decide)

def g713p1 : Rule (edge g713) :=
  labelled_rule g713 g717 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @boundg717) (by exact @boundg3) (by decide) (by decide)

theorem boundg721 : Universal (edge g721) 7 :=
  LeafCertificates.relabel g721 g407 ([2, 0, 3, 4, 1]).get true (by decide) (by decide) (by exact @boundg407) (by decide)

def g719p1 : Rule (edge g719) :=
  labelled_rule g719 g472 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @boundg472) (by exact @boundg3) (by decide) (by decide)

def g722p0 : Rule (edge g722) :=
  labelled_rule g722 g13 g724 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg724) (by decide) (by decide)

def g726p1 : Rule (edge g726) :=
  labelled_rule g726 g727 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 0 (by exact @boundg727) (by exact @boundg3) (by decide) (by decide)

def g726p2 : Rule (edge g726) :=
  labelled_rule g726 g3 g728 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    0 5 (by exact @boundg3) (by exact @boundg728) (by decide) (by decide)

theorem boundg729 : Universal (edge g729) 12 :=
  combine_pieces g729 g730 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    9 5 (by exact @boundg730) (by exact @boundg352) (by decide) (by decide)

theorem boundg731 : Universal (edge g731) 15 :=
  combine_pieces g731 g501 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7]).get
    11 7 (by exact @boundg501) (by exact @boundg407) (by decide) (by decide)

theorem boundg733 : Universal (edge g733) 15 :=
  combine_pieces g733 g532 g414 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 8 (by exact @boundg532) (by exact @boundg414) (by decide) (by decide)

theorem boundg734 : Universal (edge g734) 15 :=
  combine_pieces g734 g418 g340 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 7 (by exact @boundg418) (by exact @boundg340) (by decide) (by decide)

theorem boundg737 : Universal (edge g737) 13 :=
  combine_pieces g737 g414 g348 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 7 (by exact @boundg414) (by exact @boundg348) (by decide) (by decide)

theorem boundg738 : Universal (edge g738) 13 :=
  combine_pieces g738 g418 g352 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 5 (by exact @boundg418) (by exact @boundg352) (by decide) (by decide)

theorem boundg740 : Universal (edge g740) 12 :=
  combine_pieces g740 g414 g599 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @boundg414) (by exact @boundg599) (by decide) (by decide)

theorem boundg741 : Universal (edge g741) 12 :=
  combine_pieces g741 g418 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 4 (by exact @boundg418) (by exact @boundg92) (by decide) (by decide)

theorem boundg743 : Universal (edge g743) 11 :=
  combine_pieces g743 g414 g708 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 5 (by exact @boundg414) (by exact @boundg708) (by decide) (by decide)

theorem boundg744 : Universal (edge g744) 11 :=
  combine_pieces g744 g593 g745 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5]).get
    6 7 (by exact @boundg593) (by exact @boundg745) (by decide) (by decide)

def g742p6 : Rule (edge g742) :=
  labelled_rule g742 g26 g746 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @boundg26) (by exact @boundg746) (by decide) (by decide)

def g752p0 : Rule (edge g752) :=
  labelled_rule g752 g13 g753 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0]).get
    1 12 (by exact @boundg13) (by exact @boundg753) (by decide) (by decide)

def g757p0 : Rule (edge g757) :=
  labelled_rule g757 g13 g758 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 11 (by exact @boundg13) (by exact @boundg758) (by decide) (by decide)

theorem boundg759 : Universal (edge g759) 9 :=
  combine_pieces g759 g760 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inl 6]).get
    9 1 (by exact @boundg760) (by exact @boundg13) (by decide) (by decide)

theorem boundg762 : Universal (edge g762) 9 :=
  LeafCertificates.relabel g762 g646 ([2, 0, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg646) (by decide)

theorem boundg763 : Universal (edge g763) 7 :=
  combine_pieces g763 g764 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5]).get
    7 1 (by exact @boundg764) (by exact @boundg13) (by decide) (by decide)

def g761p3 : Rule (edge g761) :=
  labelled_rule g761 g3 g765 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg765) (by decide) (by decide)

def g768p0 : Rule (edge g768) :=
  labelled_rule g768 g3 g770 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg770) (by decide) (by decide)

def g773p3 : Rule (edge g773) :=
  labelled_rule g773 g26 g774 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @boundg26) (by exact @boundg774) (by decide) (by decide)

def g773p0 : Rule (edge g773) :=
  labelled_rule g773 g3 g775 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 9 (by exact @boundg3) (by exact @boundg775) (by decide) (by decide)

theorem boundg776 : Universal (edge g776) 15 :=
  combine_pieces g776 g509 g667 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    9 9 (by exact @boundg509) (by exact @boundg667) (by decide) (by decide)

def g778p2 : Rule (edge g778) :=
  labelled_rule g778 g24 g779 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg24) (by exact @boundg779) (by decide) (by decide)

def g778p5 : Rule (edge g778) :=
  labelled_rule g778 g3 g780 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5)]).get
    0 8 (by exact @boundg3) (by exact @boundg780) (by decide) (by decide)

noncomputable def site028385236v3 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,3,true,8,LeafCertificates.tail PortBatch.entry028385236.tree 3 true g781 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg781) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v4 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,4,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 4 false g709 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg709) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v5 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,5,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 5 false g709 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg709) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028385236v6 : LeafCertificates.Entry :=
  ⟨"c16-028385236",PortBatch.entry028385236.tree,6,false,8,LeafCertificates.tail PortBatch.entry028385236.tree 6 false g709 24 8
    (by exact @PortBatch.case028385236) (by exact @boundg709) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g782p1 : Rule (edge g782) :=
  labelled_rule g782 g784 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @boundg784) (by exact @boundg3) (by decide) (by decide)

theorem boundg785 : Universal (edge g785) 13 :=
  combine_pieces g785 g405 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 1 (by exact @boundg405) (by exact @boundg13) (by decide) (by decide)

def g786p1 : Rule (edge g786) :=
  labelled_rule g786 g787 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @boundg787) (by exact @boundg3) (by decide) (by decide)

theorem boundg788 : Universal (edge g788) 14 :=
  combine_pieces g788 g789 g667 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    7 9 (by exact @boundg789) (by exact @boundg667) (by decide) (by decide)

theorem boundg792 : Universal (edge g792) 7 :=
  combine_pieces g792 g789 g38 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1]).get
    7 2 (by exact @boundg789) (by exact @boundg38) (by decide) (by decide)

theorem boundg795 : Universal (edge g795) 6 :=
  LeafCertificates.relabel g795 g706 ([2, 1, 3, 0, 5, 4]).get true (by decide) (by decide) (by exact @boundg706) (by decide)

def g794p1 : Rule (edge g794) :=
  labelled_rule g794 g796 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @boundg796) (by exact @boundg3) (by decide) (by decide)

theorem boundg798 : Universal (edge g798) 5 :=
  LeafCertificates.relabel g798 g727 ([2, 1, 3, 4, 0]).get false (by decide) (by decide) (by exact @boundg727) (by decide)

def g797p1 : Rule (edge g797) :=
  labelled_rule g797 g799 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @boundg799) (by exact @boundg3) (by decide) (by decide)

def g797p4 : Rule (edge g797) :=
  labelled_rule g797 g800 g13 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inl 4]).get
    5 1 (by exact @boundg800) (by exact @boundg13) (by decide) (by decide)

def g801p1 : Rule (edge g801) :=
  labelled_rule g801 g802 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @boundg802) (by exact @boundg3) (by decide) (by decide)

theorem boundg804 : Universal (edge g804) 5 :=
  LeafCertificates.relabel g804 g708 ([2, 1, 3, 0]).get true (by decide) (by decide) (by exact @boundg708) (by decide)

theorem boundg806 : Universal (edge g806) 10 :=
  combine_pieces g806 g407 g800 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 4]).get
    7 5 (by exact @boundg407) (by exact @boundg800) (by decide) (by decide)

theorem boundg807 : Universal (edge g807) 11 :=
  combine_pieces g807 g667 g23 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @boundg667) (by exact @boundg23) (by decide) (by decide)

def g805p1 : Rule (edge g805) :=
  labelled_rule g805 g809 g3 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @boundg809) (by exact @boundg3) (by decide) (by decide)

theorem boundg812 : Universal (edge g812) 24 :=
  LeafCertificates.relabel g812 g781 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg781) (by decide)

theorem boundg813 : Universal (edge g813) 24 :=
  LeafCertificates.relabel g813 g709 ([0, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14]).get false (by decide) (by decide) (by exact @boundg709) (by decide)

theorem boundg816 : Universal (edge g816) 12 :=
  combine_pieces g816 g441 g13 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 1 (by exact @boundg441) (by exact @boundg13) (by decide) (by decide)

def g815p0 : Rule (edge g815) :=
  labelled_rule g815 g3 g818 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @boundg3) (by exact @boundg818) (by decide) (by decide)

def g819p0 : Rule (edge g819) :=
  labelled_rule g819 g3 g823 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @boundg3) (by exact @boundg823) (by decide) (by decide)

noncomputable def site028387620v3 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,3,false,8,LeafCertificates.tail PortBatch.entry028387620.tree 3 false g824 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg824) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v4 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,4,false,8,LeafCertificates.tail PortBatch.entry028387620.tree 4 false g824 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg824) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v5 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,5,false,8,LeafCertificates.tail PortBatch.entry028387620.tree 5 false g824 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg824) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387620v6 : LeafCertificates.Entry :=
  ⟨"c16-028387620",PortBatch.entry028387620.tree,6,false,8,LeafCertificates.tail PortBatch.entry028387620.tree 6 false g824 24 8
    (by exact @PortBatch.case028387620) (by exact @boundg824) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g828p0 : Rule (edge g828) :=
  labelled_rule g828 g24 g829 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 9 (by exact @boundg24) (by exact @boundg829) (by decide) (by decide)

def g828p3 : Rule (edge g828) :=
  labelled_rule g828 g3 g830 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @boundg3) (by exact @boundg830) (by decide) (by decide)

theorem boundg831 : Universal (edge g831) 16 :=
  combine_pieces g831 g832 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    13 7 (by exact @boundg832) (by exact @boundg211) (by decide) (by decide)

def g825p3 : Rule (edge g825) :=
  labelled_rule g825 g3 g833 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg833) (by decide) (by decide)

theorem boundg834 : Universal (edge g834) 17 :=
  combine_pieces g834 g835 g211 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 8, .inl 9]).get
    14 7 (by exact @boundg835) (by exact @boundg211) (by decide) (by decide)

theorem boundg837 : Universal (edge g837) 15 :=
  combine_pieces g837 g835 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 5 (by exact @boundg835) (by exact @boundg222) (by decide) (by decide)

theorem boundg841 : Universal (edge g841) 14 :=
  combine_pieces g841 g842 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    12 5 (by exact @boundg842) (by exact @boundg222) (by decide) (by decide)

def g844p0 : Rule (edge g844) :=
  labelled_rule g844 g24 g845 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1]).get
    2 11 (by exact @boundg24) (by exact @boundg845) (by decide) (by decide)

theorem boundg846 : Universal (edge g846) 12 :=
  combine_pieces g846 g847 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg847) (by exact @boundg92) (by decide) (by decide)

def g848p0 : Rule (edge g848) :=
  labelled_rule g848 g24 g849 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg24) (by exact @boundg849) (by decide) (by decide)

theorem boundg850 : Universal (edge g850) 11 :=
  combine_pieces g850 g847 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg847) (by exact @boundg45) (by decide) (by decide)

def g851p0 : Rule (edge g851) :=
  labelled_rule g851 g24 g852 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg852) (by decide) (by decide)

theorem boundg853 : Universal (edge g853) 11 :=
  combine_pieces g853 g854 g222 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    7 5 (by exact @boundg854) (by exact @boundg222) (by decide) (by decide)

theorem boundg856 : Universal (edge g856) 7 :=
  LeafCertificates.relabel g856 g633 ([0, 6, 3, 1, 4, 5, 2]).get true (by decide) (by decide) (by exact @boundg633) (by decide)

theorem boundg858 : Universal (edge g858) 6 :=
  LeafCertificates.relabel g858 g599 ([1, 0, 4, 2, 3]).get false (by decide) (by decide) (by exact @boundg599) (by decide)

theorem boundg859 : Universal (edge g859) 8 :=
  combine_pieces g859 g860 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    7 2 (by exact @boundg860) (by exact @boundg24) (by decide) (by decide)

def g861p0 : Rule (edge g861) :=
  labelled_rule g861 g24 g862 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1]).get
    2 6 (by exact @boundg24) (by exact @boundg862) (by decide) (by decide)

theorem boundg864 : Universal (edge g864) 8 :=
  LeafCertificates.relabel g864 g852 ([2, 0, 1, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg852) (by decide)

def g863p3 : Rule (edge g863) :=
  labelled_rule g863 g3 g865 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @boundg3) (by exact @boundg865) (by decide) (by decide)

def g866p0 : Rule (edge g866) :=
  labelled_rule g866 g24 g867 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 10 (by exact @boundg24) (by exact @boundg867) (by decide) (by decide)

def g868p9 : Rule (edge g868) :=
  labelled_rule g868 g3 g869 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 15 (by exact @boundg3) (by exact @boundg869) (by decide) (by decide)

theorem boundg870 : Universal (edge g870) 16 :=
  combine_pieces g870 g835 g253 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 6 (by exact @boundg835) (by exact @boundg253) (by decide) (by decide)

theorem boundg872 : Universal (edge g872) 13 :=
  combine_pieces g872 g873 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inl 9]).get
    13 3 (by exact @boundg873) (by exact @boundg26) (by decide) (by decide)

theorem boundg876 : Universal (edge g876) 4 :=
  LeafCertificates.relabel g876 g480 ([1, 0, 3, 2]).get false (by decide) (by decide) (by exact @boundg480) (by decide)

def g875p1 : Rule (edge g875) :=
  labelled_rule g875 g877 g13 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inl 6]).get
    8 1 (by exact @boundg877) (by exact @boundg13) (by decide) (by decide)

theorem boundg881 : Universal (edge g881) 14 :=
  combine_pieces g881 g466 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg466) (by exact @boundg593) (by decide) (by decide)

theorem boundg884 : Universal (edge g884) 12 :=
  combine_pieces g884 g466 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg466) (by exact @boundg92) (by decide) (by decide)

def g885p0 : Rule (edge g885) :=
  labelled_rule g885 g13 g886 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 10 (by exact @boundg13) (by exact @boundg886) (by decide) (by decide)

theorem boundg887 : Universal (edge g887) 11 :=
  combine_pieces g887 g466 g45 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 2 (by exact @boundg466) (by exact @boundg45) (by decide) (by decide)

def g888p0 : Rule (edge g888) :=
  labelled_rule g888 g13 g889 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 9 (by exact @boundg13) (by exact @boundg889) (by decide) (by decide)

def g888p4 : Rule (edge g888) :=
  labelled_rule g888 g890 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg890) (by exact @boundg3) (by decide) (by decide)

theorem boundg892 : Universal (edge g892) 9 :=
  LeafCertificates.relabel g892 g889 ([2, 0, 1, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg889) (by decide)

def g891p4 : Rule (edge g891) :=
  labelled_rule g891 g893 g3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @boundg893) (by exact @boundg3) (by decide) (by decide)

def g894p3 : Rule (edge g894) :=
  labelled_rule g894 g895 g3 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @boundg895) (by exact @boundg3) (by decide) (by decide)

def g894p4 : Rule (edge g894) :=
  labelled_rule g894 g13 g896 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inr (.inl 7)]).get
    1 8 (by exact @boundg13) (by exact @boundg896) (by decide) (by decide)

def g894p2 : Rule (edge g894) :=
  labelled_rule g894 g3 g897 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @boundg3) (by exact @boundg897) (by decide) (by decide)

def g898p6 : Rule (edge g898) :=
  labelled_rule g898 g13 g899 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9)]).get
    1 10 (by exact @boundg13) (by exact @boundg899) (by decide) (by decide)

theorem boundg901 : Universal (edge g901) 11 :=
  combine_pieces g901 g902 g26 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    10 3 (by exact @boundg902) (by exact @boundg26) (by decide) (by decide)

noncomputable def site028387621v3 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,3,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 3 false g903 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg903) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v4 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,4,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 4 false g903 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg903) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v5 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,5,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 5 false g903 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg903) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387621v6 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,6,false,8,LeafCertificates.tail PortBatch.entry028387621.tree 6 false g903 24 8
    (by exact @PortBatch.case028387621) (by exact @boundg903) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg905 : Universal (edge g905) 16 :=
  combine_pieces g905 g832 g340 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    13 7 (by exact @boundg832) (by exact @boundg340) (by decide) (by decide)

def g904p3 : Rule (edge g904) :=
  labelled_rule g904 g3 g907 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg907) (by decide) (by decide)

noncomputable def site028387621v8 : LeafCertificates.Entry :=
  ⟨"c16-028387621",PortBatch.entry028387621.tree,8,true,0,LeafCertificates.tail PortBatch.entry028387621.tree 8 true g908 17 0
    (by exact @PortBatch.case028387621) (by exact @boundg908) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg911 : Universal (edge g911) 15 :=
  combine_pieces g911 g835 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 5 (by exact @boundg835) (by exact @boundg352) (by decide) (by decide)

theorem boundg912 : Universal (edge g912) 14 :=
  combine_pieces g912 g839 g789 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    10 7 (by exact @boundg839) (by exact @boundg789) (by decide) (by decide)

theorem boundg915 : Universal (edge g915) 14 :=
  combine_pieces g915 g842 g352 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8]).get
    12 5 (by exact @boundg842) (by exact @boundg352) (by decide) (by decide)

theorem boundg916 : Universal (edge g916) 13 :=
  combine_pieces g916 g414 g789 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    8 7 (by exact @boundg414) (by exact @boundg789) (by decide) (by decide)

theorem boundg918 : Universal (edge g918) 11 :=
  combine_pieces g918 g789 g599 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 6 (by exact @boundg789) (by exact @boundg599) (by decide) (by decide)

theorem boundg919 : Universal (edge g919) 12 :=
  combine_pieces g919 g920 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg920) (by exact @boundg92) (by decide) (by decide)

def g921p0 : Rule (edge g921) :=
  labelled_rule g921 g24 g922 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 9 (by exact @boundg24) (by exact @boundg922) (by decide) (by decide)

def g923p0 : Rule (edge g923) :=
  labelled_rule g923 g24 g924 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 8 (by exact @boundg24) (by exact @boundg924) (by decide) (by decide)

theorem boundg931 : Universal (edge g931) 7 :=
  LeafCertificates.relabel g931 g487 ([2, 1, 6, 3, 0, 4, 5]).get false (by decide) (by decide) (by exact @boundg487) (by decide)

def g932p0 : Rule (edge g932) :=
  labelled_rule g932 g24 g933 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1]).get
    2 10 (by exact @boundg24) (by exact @boundg933) (by decide) (by decide)

theorem boundg935 : Universal (edge g935) 8 :=
  LeafCertificates.relabel g935 g924 ([2, 0, 1, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @boundg924) (by decide)

theorem boundg939 : Universal (edge g939) 7 :=
  combine_pieces g939 g789 g13 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 1 (by exact @boundg789) (by exact @boundg13) (by decide) (by decide)

def g938p2 : Rule (edge g938) :=
  labelled_rule g938 g940 g3 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @boundg940) (by exact @boundg3) (by decide) (by decide)

def g941p0 : Rule (edge g941) :=
  labelled_rule g941 g24 g942 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1]).get
    2 5 (by exact @boundg24) (by exact @boundg942) (by decide) (by decide)

def g944p0 : Rule (edge g944) :=
  labelled_rule g944 g24 g945 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1]).get
    2 4 (by exact @boundg24) (by exact @boundg945) (by decide) (by decide)

theorem boundg948 : Universal (edge g948) 13 :=
  combine_pieces g948 g873 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9]).get
    13 2 (by exact @boundg873) (by exact @boundg24) (by decide) (by decide)

theorem boundg953 : Universal (edge g953) 14 :=
  combine_pieces g953 g501 g593 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @boundg501) (by exact @boundg593) (by decide) (by decide)

theorem boundg957 : Universal (edge g957) 12 :=
  combine_pieces g957 g501 g92 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @boundg501) (by exact @boundg92) (by decide) (by decide)

def g954p3 : Rule (edge g954) :=
  labelled_rule g954 g3 g511 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @boundg3) (by exact @boundg511) (by decide) (by decide)

theorem boundg959 : Universal (edge g959) 9 :=
  combine_pieces g959 g760 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    9 2 (by exact @boundg760) (by exact @boundg24) (by decide) (by decide)

def g958p3 : Rule (edge g958) :=
  labelled_rule g958 g3 g960 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @boundg3) (by exact @boundg960) (by decide) (by decide)

theorem boundg962 : Universal (edge g962) 10 :=
  combine_pieces g962 g902 g24 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7]).get
    10 2 (by exact @boundg902) (by exact @boundg24) (by decide) (by decide)

noncomputable def site028387622v3 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,3,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 3 false g963 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg963) (by decide) {3,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v4 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,4,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 4 false g963 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg963) (by decide) {4,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v5 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,5,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 5 false g963 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg963) (by decide) {5,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

noncomputable def site028387622v6 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,6,false,8,LeafCertificates.tail PortBatch.entry028387622.tree 6 false g963 24 8
    (by exact @PortBatch.case028387622) (by exact @boundg963) (by decide) {6,2}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

theorem boundg966 : Universal (edge g966) 16 :=
  combine_pieces g966 g832 g407 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 7, .inl 8]).get
    13 7 (by exact @boundg832) (by exact @boundg407) (by decide) (by decide)

def g964p3 : Rule (edge g964) :=
  labelled_rule g964 g3 g969 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @boundg3) (by exact @boundg969) (by decide) (by decide)

def g970p0 : Rule (edge g970) :=
  labelled_rule g970 g24 g971 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1]).get
    2 9 (by exact @boundg24) (by exact @boundg971) (by decide) (by decide)

noncomputable def site028387622v8 : LeafCertificates.Entry :=
  ⟨"c16-028387622",PortBatch.entry028387622.tree,8,true,0,LeafCertificates.tail PortBatch.entry028387622.tree 8 true g972 17 0
    (by exact @PortBatch.case028387622) (by exact @boundg972) (by decide) {8,0,9}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

end SumnerLocal.ThreeArmBounds.Pivot.PureSites

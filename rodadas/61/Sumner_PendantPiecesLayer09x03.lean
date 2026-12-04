import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer08x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg854 : Universal (edge g854) 14 :=
  combine_pieces g854 g703 g19 ([.inl 0, .inr 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @boundg703) (by exact @boundg19) (by decide) (by decide)

def g841p1 : Rule (edge g841) :=
  labelled_rule g841 g850 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @boundg850) (by exact @boundg55) (by decide) (by decide)

def g832p1 : Rule (edge g832) :=
  labelled_rule g832 g840 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @boundg840) (by exact @boundg22) (by decide) (by decide)

def g861p6 : Rule (edge g861) :=
  labelled_rule g861 g862 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7]).get
    9 4 (by exact @boundg862) (by exact @boundg45) (by decide) (by decide)

theorem boundg885 : Universal (edge g885) 14 :=
  ScoreSeed.by_scores ([g885p0, g885p1, g885p4] : List (Rule (edge g885))).get 14 6 8 (by decide) (PortOrder.turn_middle (D:=edge g885) (E:=edge g886) (by decide) middle62 (by decide))

theorem boundg895 : Universal (edge g895) 14 :=
  combine_pieces g895 g703 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    14 2 (by exact @boundg703) (by exact @boundg55) (by decide) (by decide)

def g905p1 : Rule (edge g905) :=
  labelled_rule g905 g906 g45 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 4 (by exact @boundg906) (by exact @boundg45) (by decide) (by decide)

def g907p7 : Rule (edge g907) :=
  labelled_rule g907 g909 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 4 (by exact @boundg909) (by exact @boundg45) (by decide) (by decide)

def g910p6 : Rule (edge g910) :=
  labelled_rule g910 g912 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg912) (by exact @boundg45) (by decide) (by decide)

def g910p1 : Rule (edge g910) :=
  labelled_rule g910 g906 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 2 (by exact @boundg906) (by exact @boundg55) (by decide) (by decide)

def g913p5 : Rule (edge g913) :=
  labelled_rule g913 g915 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg915) (by exact @boundg45) (by decide) (by decide)

def g913p1 : Rule (edge g913) :=
  labelled_rule g913 g906 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 1 (by exact @boundg906) (by exact @boundg19) (by decide) (by decide)

def g916p1 : Rule (edge g916) :=
  labelled_rule g916 g906 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 0 (by exact @boundg906) (by exact @boundg14) (by decide) (by decide)

def g907p1 : Rule (edge g907) :=
  labelled_rule g907 g906 g22 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 3 (by exact @boundg906) (by exact @boundg22) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

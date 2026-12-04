import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer07x02

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g881p1 : Rule (edge g881) :=
  labelled_rule g881 g884 g19 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 1 (by exact @boundg884) (by exact @boundg19) (by decide) (by decide)

def g885p1 : Rule (edge g885) :=
  labelled_rule g885 g884 g14 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @boundg884) (by exact @boundg14) (by decide) (by decide)

def g875p1 : Rule (edge g875) :=
  labelled_rule g875 g880 g55 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 2 (by exact @boundg880) (by exact @boundg55) (by decide) (by decide)

def g893p0 : Rule (edge g893) :=
  labelled_rule g893 g14 g894 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @boundg14) (by exact @boundg894) (by decide) (by decide)

theorem boundg906 : Universal (edge g906) 17 :=
  combine_pieces g906 g748 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @boundg748) (by exact @boundg55) (by decide) (by decide)

theorem boundg909 : Universal (edge g909) 15 :=
  combine_pieces g909 g711 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @boundg711) (by exact @boundg55) (by decide) (by decide)

theorem boundg912 : Universal (edge g912) 14 :=
  combine_pieces g912 g716 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8]).get
    14 2 (by exact @boundg716) (by exact @boundg55) (by decide) (by decide)

theorem boundg915 : Universal (edge g915) 12 :=
  combine_pieces g915 g718 g55 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @boundg718) (by exact @boundg55) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

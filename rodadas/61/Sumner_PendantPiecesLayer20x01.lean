import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer19x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem fixed226798820v0on0e0 : Universal (edge g661) 28 :=
  by_window ([g661p8, g661p9] : List (Rule (edge g661))).get 28 13 0 (by decide) (by decide)

theorem fixed226798820v0on2e0 : Universal (edge g690) 32 :=
  by_window ([g690p8, g690p9] : List (Rule (edge g690))).get 32 16 0 (by decide) (by decide)

def g717p2 : Rule (edge g717) :=
  labelled_rule g717 g720 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg720) (by exact @boundg14) (by decide) (by decide)

def g771p2 : Rule (edge g771) :=
  labelled_rule g771 g776 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 0 (by exact @boundg776) (by exact @boundg14) (by decide) (by decide)

def g827p2 : Rule (edge g827) :=
  labelled_rule g827 g832 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 0 (by exact @boundg832) (by exact @boundg14) (by decide) (by decide)

def g865p2 : Rule (edge g865) :=
  labelled_rule g865 g869 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg869) (by exact @boundg14) (by decide) (by decide)

def g893p2 : Rule (edge g893) :=
  labelled_rule g893 g896 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg896) (by exact @boundg14) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

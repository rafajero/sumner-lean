import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer06x03

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g896p6 : Rule (edge g896) :=
  labelled_rule g896 g898 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 4 (by exact @boundg898) (by exact @boundg45) (by decide) (by decide)

def g899p5 : Rule (edge g899) :=
  labelled_rule g899 g900 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 4 (by exact @boundg900) (by exact @boundg45) (by decide) (by decide)

def g901p0 : Rule (edge g901) :=
  labelled_rule g901 g14 g902 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @boundg14) (by exact @boundg902) (by decide) (by decide)

def g901p5 : Rule (edge g901) :=
  labelled_rule g901 g900 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @boundg900) (by exact @boundg22) (by decide) (by decide)

def g907p0 : Rule (edge g907) :=
  labelled_rule g907 g14 g908 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @boundg14) (by exact @boundg908) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

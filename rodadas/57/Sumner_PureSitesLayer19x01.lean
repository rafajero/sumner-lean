import Sumner_LeafCertificates
import Sumner_PureSites01
import Sumner_PureSitesLayer01x01
import Sumner_PureSitesLayer01x02
import Sumner_PureSitesLayer01x04
import Sumner_PureSitesLayer01x05
import Sumner_PureSitesLayer02x01
import Sumner_PureSitesLayer03x01
import Sumner_PureSitesLayer18x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem boundg467 : Universal (edge g467) 24 :=
  ScoreSeed.by_scores ([g467p0, g467p8, g467p3, g467p6] : List (Rule (edge g467))).get 24 10 13 (by decide) middle57

def g573p10 : Rule (edge g573) :=
  labelled_rule g573 g3 g594 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @boundg3) (by exact @boundg594) (by decide) (by decide)

def g913p3 : Rule (edge g913) :=
  labelled_rule g913 g3 g917 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @boundg3) (by exact @boundg917) (by decide) (by decide)

def g973p3 : Rule (edge g973) :=
  labelled_rule g973 g3 g977 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @boundg3) (by exact @boundg977) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PureSites

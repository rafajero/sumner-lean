import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer07x03
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer13x01
import Sumner_PendantPiecesLayer18x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site030184714v6o : PendantPivot.Record :=
  ⟨"c16-030184714",g416,6,true,0,prunedExtra030184714v6o,fun r t extra h ok => by exact @case030184714v6o r t extra h ok⟩

noncomputable def site030184714v11o : PendantPivot.Record :=
  ⟨"c16-030184714",g416,11,true,0,prunedExtra030184714v11o,fun r t extra h ok => by exact @case030184714v11o r t extra h ok⟩

noncomputable def site030184716v1o : PendantPivot.Record :=
  ⟨"c16-030184716",g438,1,true,0,prunedExtra030184716v1o,fun r t extra h ok => by exact @case030184716v1o r t extra h ok⟩

def g661p9 : Rule (edge g661) :=
  labelled_rule g661 g664 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 0 (by exact @boundg664) (by exact @boundg14) (by decide) (by decide)

theorem pruned226798820v0on1 : Universal (PendantPivot.Forward (edge g659) roots226798820v0o 1) 30 :=
  PendantPivot.pruned_certificate (edge g659) roots226798820v0o g672 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15]).get) (by decide) (by decide) (by exact @fixed226798820v0on1e0)

def g690p9 : Rule (edge g690) :=
  labelled_rule g690 g694 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @boundg694) (by exact @boundg14) (by decide) (by decide)

theorem boundg720 : Universal (edge g720) 22 :=
  ScoreSeed.by_scores ([g720p0, g720p1, g720p7, g720p2] : List (Rule (edge g720))).get 22 10 12 (by decide) middle44

theorem boundg776 : Universal (edge g776) 25 :=
  by_window ([g776p7, g776p8] : List (Rule (edge g776))).get 25 12 0 (by decide) (by decide)

theorem pruned226798826v0on2 : Universal (PendantPivot.Forward (edge g758) roots226798826v0o 2) 32 :=
  PendantPivot.pruned_certificate (edge g758) roots226798826v0o g803 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed226798826v0on2e0)

theorem boundg832 : Universal (edge g832) 25 :=
  ScoreSeed.by_scores ([g832p0, g832p6, g832p2, g832p1] : List (Rule (edge g832))).get 25 11 14 (by decide) middle56

theorem pruned226798831v0on0 : Universal (PendantPivot.Forward (edge g856) roots226798831v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g856) roots226798831v0o g857 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed226798831v0on0e0)

theorem boundg869 : Universal (edge g869) 23 :=
  ScoreSeed.by_scores ([g869p0, g869p7, g869p2, g869p1] : List (Rule (edge g869))).get 23 10 15 (by decide) middle59

theorem boundg896 : Universal (edge g896) 22 :=
  ScoreSeed.by_scores ([g896p0, g896p6, g896p1, g896p2] : List (Rule (edge g896))).get 22 10 13 (by decide) middle64

theorem pruned226798831v0on3 : Universal (PendantPivot.Forward (edge g856) roots226798831v0o 3) 34 :=
  PendantPivot.pruned_certificate (edge g856) roots226798831v0o g905 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed226798831v0on3e0)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

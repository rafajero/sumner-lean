import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01
import Sumner_PendantPiecesLayer17x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site030184668v1o : PendantPivot.Record :=
  ⟨"c16-030184668",g261,1,true,3,prunedExtra030184668v1o,fun r t extra h ok => by exact @case030184668v1o r t extra h ok⟩

noncomputable def site030184679v6o : PendantPivot.Record :=
  ⟨"c16-030184679",g271,6,true,0,prunedExtra030184679v6o,fun r t extra h ok => by exact @case030184679v6o r t extra h ok⟩

noncomputable def site030184681v1o : PendantPivot.Record :=
  ⟨"c16-030184681",g292,1,true,1,prunedExtra030184681v1o,fun r t extra h ok => by exact @case030184681v1o r t extra h ok⟩

noncomputable def site030184714v1o : PendantPivot.Record :=
  ⟨"c16-030184714",g416,1,true,0,prunedExtra030184714v1o,fun r t extra h ok => by exact @case030184714v1o r t extra h ok⟩

theorem case030184714v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184714v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g416) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g416)) (p:=6) (edge g430) roots030184714v6o 1
    ⟨label030184714v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g430) roots030184714v6o (by exact @boundg430)
    (by omega) (by decide) (fun h => by exact @short030184714v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184714v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184714v11o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184714v11o t≤extra) :
    Universal (PendantPivot.Growth (edge g416) 11 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g416)) (p:=11) (edge g434) roots030184714v11o 1
    ⟨label030184714v11o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g434) roots030184714v11o (by exact @boundg434)
    (by omega) (by decide) (fun h => by exact @short030184714v11o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184714v11o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184716v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184716v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g438) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g438)) (p:=1) (edge g439) roots030184716v1o 2
    ⟨label030184716v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g439) roots030184716v1o (by exact @boundg439)
    (by omega) (by decide) (fun h => by exact @short030184716v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184716v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184722v11o : PendantPivot.Record :=
  ⟨"c16-030184722",g481,11,true,0,prunedExtra030184722v11o,fun r t extra h ok => by exact @case030184722v11o r t extra h ok⟩

noncomputable def site224216674v1i : PendantPivot.Record :=
  ⟨"c16-224216674",g627,1,false,0,prunedExtra224216674v1i,fun r t extra h ok => by exact @case224216674v1i r t extra h ok⟩

theorem boundg664 : Universal (edge g664) 23 :=
  by_window ([g664p8, g664p9, g664p1] : List (Rule (edge g664))).get 23 11 0 (by decide) (by decide)

theorem fixed226798820v0on1e0 : Universal (edge g672) 30 :=
  by_window ([g672p8, g672p2] : List (Rule (edge g672))).get 30 14 0 (by decide) (by decide)

theorem boundg694 : Universal (edge g694) 26 :=
  ScoreSeed.by_scores ([g694p0, g694p8, g694p9, g694p1] : List (Rule (edge g694))).get 26 12 15 (by decide) middle40

def g720p2 : Rule (edge g720) :=
  labelled_rule g720 g726 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 0 (by exact @boundg726) (by exact @boundg14) (by decide) (by decide)

def g776p8 : Rule (edge g776) :=
  labelled_rule g776 g780 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg780) (by exact @boundg14) (by decide) (by decide)

theorem fixed226798826v0on2e0 : Universal (edge g803) 32 :=
  by_window ([g803p8, g803p2] : List (Rule (edge g803))).get 32 15 0 (by decide) (by decide)

def g832p2 : Rule (edge g832) :=
  labelled_rule g832 g837 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg837) (by exact @boundg14) (by decide) (by decide)

theorem fixed226798831v0on0e0 : Universal (edge g857) 28 :=
  by_window ([g857p1, g857p2] : List (Rule (edge g857))).get 28 13 0 (by decide) (by decide)

def g869p2 : Rule (edge g869) :=
  labelled_rule g869 g873 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg873) (by exact @boundg14) (by decide) (by decide)

def g896p2 : Rule (edge g896) :=
  labelled_rule g896 g899 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg899) (by exact @boundg14) (by decide) (by decide)

theorem fixed226798831v0on3e0 : Universal (edge g905) 34 :=
  by_window ([g905p1, g905p2] : List (Rule (edge g905))).get 34 17 0 (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

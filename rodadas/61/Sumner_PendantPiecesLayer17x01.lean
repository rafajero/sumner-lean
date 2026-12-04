import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x08
import Sumner_PendantPiecesLayer01x09
import Sumner_PendantPiecesLayer01x10
import Sumner_PendantPiecesLayer01x11
import Sumner_PendantPiecesLayer01x12
import Sumner_PendantPiecesLayer01x13
import Sumner_PendantPiecesLayer01x14
import Sumner_PendantPiecesLayer01x15
import Sumner_PendantPiecesLayer02x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer07x03
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01
import Sumner_PendantPiecesLayer16x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site030184666v1o : PendantPivot.Record :=
  ⟨"c16-030184666",g239,1,true,2,prunedExtra030184666v1o,fun r t extra h ok => by exact @case030184666v1o r t extra h ok⟩

theorem case030184668v1o (r t extra : ℕ) (_margin : 3≤r+2*t+extra) (ok : prunedExtra030184668v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g261) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g261)) (p:=1) (edge g262) roots030184668v1o 2
    ⟨label030184668v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=20) (a:=2+r) (t:=t) (extra:=extra) (edge g262) roots030184668v1o (by exact @boundg262)
    (by omega) (by decide) (fun h => by exact @short030184668v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184668v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184679v1o : PendantPivot.Record :=
  ⟨"c16-030184679",g271,1,true,0,prunedExtra030184679v1o,fun r t extra h ok => by exact @case030184679v1o r t extra h ok⟩

theorem case030184679v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184679v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g271) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g271)) (p:=6) (edge g287) roots030184679v6o 1
    ⟨label030184679v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g287) roots030184679v6o (by exact @boundg287)
    (by omega) (by decide) (fun h => by exact @short030184679v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184679v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184681v1o (r t extra : ℕ) (_margin : 1≤r+2*t+extra) (ok : prunedExtra030184681v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g292) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g292)) (p:=1) (edge g293) roots030184681v1o 2
    ⟨label030184681v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=2+r) (t:=t) (extra:=extra) (edge g293) roots030184681v1o (by exact @boundg293)
    (by omega) (by decide) (fun h => by exact @short030184681v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184681v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184690v1o : PendantPivot.Record :=
  ⟨"c16-030184690",g331,1,true,0,prunedExtra030184690v1o,fun r t extra h ok => by exact @case030184690v1o r t extra h ok⟩

noncomputable def site030184690v6o : PendantPivot.Record :=
  ⟨"c16-030184690",g331,6,true,0,prunedExtra030184690v6o,fun r t extra h ok => by exact @case030184690v6o r t extra h ok⟩

noncomputable def site030184692v6o : PendantPivot.Record :=
  ⟨"c16-030184692",g344,6,true,1,prunedExtra030184692v6o,fun r t extra h ok => by exact @case030184692v6o r t extra h ok⟩

theorem case030184714v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184714v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g416) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g416)) (p:=1) (edge g417) roots030184714v1o 1
    ⟨label030184714v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g417) roots030184714v1o (by exact @boundg417)
    (by omega) (by decide) (fun h => by exact @short030184714v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184714v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184714v6o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184714v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g430) roots030184714v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v6on2 R ht (by omega)

theorem short030184714v11o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184714v11o j≤ext) :
    Universal (PendantPivot.Forward (edge g434) roots030184714v11o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v11on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v11on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v11on2 R ht (by omega)

theorem short030184716v1o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184716v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g439) roots030184716v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184716v1on3 R ht (by omega)

noncomputable def site030184716v11o : PendantPivot.Record :=
  ⟨"c16-030184716",g438,11,true,0,prunedExtra030184716v11o,fun r t extra h ok => by exact @case030184716v11o r t extra h ok⟩

noncomputable def site030184721v6o : PendantPivot.Record :=
  ⟨"c16-030184721",g462,6,true,0,prunedExtra030184721v6o,fun r t extra h ok => by exact @case030184721v6o r t extra h ok⟩

noncomputable def site030184722v6o : PendantPivot.Record :=
  ⟨"c16-030184722",g481,6,true,0,prunedExtra030184722v6o,fun r t extra h ok => by exact @case030184722v6o r t extra h ok⟩

theorem case030184722v11o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184722v11o t≤extra) :
    Universal (PendantPivot.Growth (edge g481) 11 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g481)) (p:=11) (edge g493) roots030184722v11o 2
    ⟨label030184722v11o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g493) roots030184722v11o (by exact @boundg493)
    (by omega) (by decide) (fun h => by exact @short030184722v11o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184722v11o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site131402672v2i : PendantPivot.Record :=
  ⟨"c16-131402672",g530,2,false,1,prunedExtra131402672v2i,fun r t extra h ok => by exact @case131402672v2i r t extra h ok⟩

theorem case224216674v1i (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra224216674v1i t≤extra) :
    Universal (PendantPivot.Growth (edge g627) 1 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g627))) (p:=1) (edge g628) roots224216674v1i 2
    ⟨label224216674v1i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g628) roots224216674v1i (by exact @boundg628)
    (by omega) (by decide) (fun h => by exact @short224216674v1i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots224216674v1i.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

def g664p9 : Rule (edge g664) :=
  labelled_rule g664 g665 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @boundg665) (by exact @boundg14) (by decide) (by decide)

def g672p2 : Rule (edge g672) :=
  labelled_rule g672 g677 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 0 (by exact @boundg677) (by exact @boundg14) (by decide) (by decide)

def g694p9 : Rule (edge g694) :=
  labelled_rule g694 g697 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @boundg697) (by exact @boundg14) (by decide) (by decide)

theorem boundg726 : Universal (edge g726) 21 :=
  ScoreSeed.by_scores ([g726p0, g726p6, g726p1, g726p2] : List (Rule (edge g726))).get 21 9 11 (by decide) middle45

theorem boundg780 : Universal (edge g780) 21 :=
  ScoreSeed.by_scores ([g780p0, g780p7, g780p8] : List (Rule (edge g780))).get 21 9 14 (by decide) middle50

def g803p2 : Rule (edge g803) :=
  labelled_rule g803 g808 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 0 (by exact @boundg808) (by exact @boundg14) (by decide) (by decide)

theorem boundg837 : Universal (edge g837) 22 :=
  by_window ([g837p5, g837p1, g837p6] : List (Rule (edge g837))).get 22 11 0 (by decide) (by decide)

def g857p2 : Rule (edge g857) :=
  labelled_rule g857 g859 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg859) (by exact @boundg14) (by decide) (by decide)

theorem boundg873 : Universal (edge g873) 20 :=
  by_window ([g873p6, g873p1, g873p7] : List (Rule (edge g873))).get 20 10 0 (by decide) (by decide)

theorem boundg899 : Universal (edge g899) 20 :=
  by_window ([g899p5, g899p1, g899p6] : List (Rule (edge g899))).get 20 10 0 (by decide) (by decide)

def g905p2 : Rule (edge g905) :=
  labelled_rule g905 g907 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @boundg907) (by exact @boundg14) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

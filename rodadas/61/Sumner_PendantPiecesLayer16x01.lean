import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x04
import Sumner_PendantPiecesLayer01x05
import Sumner_PendantPiecesLayer01x06
import Sumner_PendantPiecesLayer01x07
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
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x03
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01
import Sumner_PendantPiecesLayer13x01
import Sumner_PendantPiecesLayer15x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site030184658v1o : PendantPivot.Record :=
  ⟨"c16-030184658",g223,1,true,0,prunedExtra030184658v1o,fun r t extra h ok => by exact @case030184658v1o r t extra h ok⟩

noncomputable def site030184658v6o : PendantPivot.Record :=
  ⟨"c16-030184658",g223,6,true,0,prunedExtra030184658v6o,fun r t extra h ok => by exact @case030184658v6o r t extra h ok⟩

theorem case030184666v1o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra030184666v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g239) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g239)) (p:=1) (edge g240) roots030184666v1o 1
    ⟨label030184666v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=20) (a:=1+r) (t:=t) (extra:=extra) (edge g240) roots030184666v1o (by exact @boundg240)
    (by omega) (by decide) (fun h => by exact @short030184666v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184666v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184668v1o (j ext : ℕ) (h : 13+j<20) (ok : prunedExtra030184668v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g262) roots030184668v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on4 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on5 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184668v1on6 R ht (by omega)

theorem case030184679v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184679v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g271) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g271)) (p:=1) (edge g272) roots030184679v1o 1
    ⟨label030184679v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g272) roots030184679v1o (by exact @boundg272)
    (by omega) (by decide) (fun h => by exact @short030184679v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184679v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184679v6o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra030184679v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g287) roots030184679v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v6on3 R ht (by omega)

theorem short030184681v1o (j ext : ℕ) (h : 13+j<18) (ok : prunedExtra030184681v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g293) roots030184681v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v1on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v1on4 R ht (by omega)

noncomputable def site030184681v6o : PendantPivot.Record :=
  ⟨"c16-030184681",g292,6,true,0,prunedExtra030184681v6o,fun r t extra h ok => by exact @case030184681v6o r t extra h ok⟩

noncomputable def site030184683v6o : PendantPivot.Record :=
  ⟨"c16-030184683",g315,6,true,0,prunedExtra030184683v6o,fun r t extra h ok => by exact @case030184683v6o r t extra h ok⟩

theorem case030184690v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184690v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g331) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g331)) (p:=1) (edge g332) roots030184690v1o 2
    ⟨label030184690v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g332) roots030184690v1o (by exact @boundg332)
    (by omega) (by decide) (fun h => by exact @short030184690v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184690v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184690v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184690v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g331) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g331)) (p:=6) (edge g339) roots030184690v6o 2
    ⟨label030184690v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g339) roots030184690v6o (by exact @boundg339)
    (by omega) (by decide) (fun h => by exact @short030184690v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184690v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184692v6o (r t extra : ℕ) (_margin : 1≤r+2*t+extra) (ok : prunedExtra030184692v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g344) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g344)) (p:=6) (edge g345) roots030184692v6o 2
    ⟨label030184692v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=2+r) (t:=t) (extra:=extra) (edge g345) roots030184692v6o (by exact @boundg345)
    (by omega) (by decide) (fun h => by exact @short030184692v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184692v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184700v1o : PendantPivot.Record :=
  ⟨"c16-030184700",g372,1,true,0,prunedExtra030184700v1o,fun r t extra h ok => by exact @case030184700v1o r t extra h ok⟩

theorem short030184714v1o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184714v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g417) roots030184714v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184714v1on2 R ht (by omega)

theorem pruned030184714v6on2 : Universal (PendantPivot.Forward (edge g430) roots030184714v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g430) roots030184714v6o g433 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184714v6on2e0)

theorem pruned030184714v11on2 : Universal (PendantPivot.Forward (edge g434) roots030184714v11o 2) 32 :=
  PendantPivot.pruned_certificate (edge g434) roots030184714v11o g437 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184714v11on2e0)

theorem pruned030184716v1on3 : Universal (PendantPivot.Forward (edge g439) roots030184716v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g439) roots030184716v1o g443 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184716v1on3e0)

noncomputable def site030184716v6o : PendantPivot.Record :=
  ⟨"c16-030184716",g438,6,true,0,prunedExtra030184716v6o,fun r t extra h ok => by exact @case030184716v6o r t extra h ok⟩

theorem case030184716v11o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184716v11o t≤extra) :
    Universal (PendantPivot.Growth (edge g438) 11 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g438)) (p:=11) (edge g459) roots030184716v11o 1
    ⟨label030184716v11o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g459) roots030184716v11o (by exact @boundg459)
    (by omega) (by decide) (fun h => by exact @short030184716v11o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184716v11o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184721v1o : PendantPivot.Record :=
  ⟨"c16-030184721",g462,1,true,0,prunedExtra030184721v1o,fun r t extra h ok => by exact @case030184721v1o r t extra h ok⟩

theorem case030184721v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184721v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g462) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g462)) (p:=6) (edge g468) roots030184721v6o 2
    ⟨label030184721v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g468) roots030184721v6o (by exact @boundg468)
    (by omega) (by decide) (fun h => by exact @short030184721v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184721v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184722v1o : PendantPivot.Record :=
  ⟨"c16-030184722",g481,1,true,0,prunedExtra030184722v1o,fun r t extra h ok => by exact @case030184722v1o r t extra h ok⟩

theorem case030184722v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184722v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g481) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g481)) (p:=6) (edge g489) roots030184722v6o 2
    ⟨label030184722v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g489) roots030184722v6o (by exact @boundg489)
    (by omega) (by decide) (fun h => by exact @short030184722v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184722v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg493 : Universal (edge g493) 16 :=
  LeafCertificates.relabel g493 g489 ([0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 6, 7]).get false (by decide) (by decide) (by exact @boundg489) (by decide)

theorem case131402672v2i (r t extra : ℕ) (_margin : 1≤r+2*t+extra) (ok : prunedExtra131402672v2i t≤extra) :
    Universal (PendantPivot.Growth (edge g530) 2 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g530))) (p:=2) (edge g531) roots131402672v2i 2
    ⟨label131402672v2i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=2+r) (t:=t) (extra:=extra) (edge g531) roots131402672v2i (by exact @boundg531)
    (by omega) (by decide) (fun h => by exact @short131402672v2i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots131402672v2i.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site213639142v3o : PendantPivot.Record :=
  ⟨"c16-213639142",g552,3,true,1,prunedExtra213639142v3o,fun r t extra h ok => by exact @case213639142v3o r t extra h ok⟩

theorem short224216674v1i (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra224216674v1i j≤ext) :
    Universal (PendantPivot.Forward (edge g628) roots224216674v1i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216674v1in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216674v1in1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned224216674v1in2 R ht (by omega)

theorem boundg665 : Universal (edge g665) 20 :=
  by_window ([g665p1, g665p8, g665p2] : List (Rule (edge g665))).get 20 9 0 (by decide) (by decide)

theorem boundg677 : Universal (edge g677) 26 :=
  by_window ([g677p7, g677p8] : List (Rule (edge g677))).get 26 12 0 (by decide) (by decide)

theorem boundg697 : Universal (edge g697) 23 :=
  ScoreSeed.by_scores ([g697p0, g697p1, g697p8, g697p13] : List (Rule (edge g697))).get 23 11 13 (by decide) middle41

def g726p2 : Rule (edge g726) :=
  labelled_rule g726 g731 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 0 (by exact @boundg731) (by exact @boundg14) (by decide) (by decide)

def g780p8 : Rule (edge g780) :=
  labelled_rule g780 g783 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg783) (by exact @boundg14) (by decide) (by decide)

theorem boundg808 : Universal (edge g808) 28 :=
  by_window ([g808p7, g808p2] : List (Rule (edge g808))).get 28 13 0 (by decide) (by decide)

def g837p6 : Rule (edge g837) :=
  labelled_rule g837 g841 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @boundg841) (by exact @boundg14) (by decide) (by decide)

theorem boundg859 : Universal (edge g859) 22 :=
  by_window ([g859p7, g859p2, g859p1] : List (Rule (edge g859))).get 22 11 0 (by decide) (by decide)

def g873p7 : Rule (edge g873) :=
  labelled_rule g873 g875 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg875) (by exact @boundg14) (by decide) (by decide)

def g899p6 : Rule (edge g899) :=
  labelled_rule g899 g901 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg901) (by exact @boundg14) (by decide) (by decide)

theorem boundg907 : Universal (edge g907) 27 :=
  ScoreSeed.by_scores ([g907p0, g907p7, g907p2, g907p1] : List (Rule (edge g907))).get 27 12 15 (by decide) middle66

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

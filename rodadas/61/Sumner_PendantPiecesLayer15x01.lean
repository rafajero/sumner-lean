import Sumner_PendantLabels
import Sumner_PendantPiecesLayer01x01
import Sumner_PendantPiecesLayer01x02
import Sumner_PendantPiecesLayer01x03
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
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer07x03
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer08x03
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01
import Sumner_PendantPiecesLayer14x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def site028385236v0o : PendantPivot.Record :=
  ⟨"c16-028385236",g10,0,true,0,prunedExtra028385236v0o,fun r t extra h ok => by exact @case028385236v0o r t extra h ok⟩

noncomputable def site329254970v0i : PendantPivot.Record :=
  ⟨"c16-329254970",g38,0,false,0,prunedExtra329254970v0i,fun r t extra h ok => by exact @case329254970v0i r t extra h ok⟩

noncomputable def site030184620v1o : PendantPivot.Record :=
  ⟨"c16-030184620",g120,1,true,2,prunedExtra030184620v1o,fun r t extra h ok => by exact @case030184620v1o r t extra h ok⟩

noncomputable def site030184637v1o : PendantPivot.Record :=
  ⟨"c16-030184637",g153,1,true,0,prunedExtra030184637v1o,fun r t extra h ok => by exact @case030184637v1o r t extra h ok⟩

noncomputable def site030184648v6o : PendantPivot.Record :=
  ⟨"c16-030184648",g158,6,true,0,prunedExtra030184648v6o,fun r t extra h ok => by exact @case030184648v6o r t extra h ok⟩

noncomputable def site030184650v6o : PendantPivot.Record :=
  ⟨"c16-030184650",g179,6,true,0,prunedExtra030184650v6o,fun r t extra h ok => by exact @case030184650v6o r t extra h ok⟩

theorem case030184658v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184658v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g223) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g223)) (p:=1) (edge g224) roots030184658v1o 1
    ⟨label030184658v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g224) roots030184658v1o (by exact @boundg224)
    (by omega) (by decide) (fun h => by exact @short030184658v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184658v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184658v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184658v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g223) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g223)) (p:=6) (edge g228) roots030184658v6o 1
    ⟨label030184658v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g228) roots030184658v6o (by exact @boundg228)
    (by omega) (by decide) (fun h => by exact @short030184658v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184658v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184660v6o : PendantPivot.Record :=
  ⟨"c16-030184660",g232,6,true,1,prunedExtra030184660v6o,fun r t extra h ok => by exact @case030184660v6o r t extra h ok⟩

theorem short030184666v1o (j ext : ℕ) (h : 14+j<20) (ok : prunedExtra030184666v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g240) roots030184666v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on4 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184666v1on5 R ht (by omega)

theorem pruned030184668v1on3 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g267 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184668v1on3e0)

theorem short030184679v1o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra030184679v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g272) roots030184679v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184679v1on3 R ht (by omega)

theorem pruned030184679v6on2 : Universal (PendantPivot.Forward (edge g287) roots030184679v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g287) roots030184679v6o g290 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184679v6on2e0)

theorem pruned030184681v1on3 : Universal (PendantPivot.Forward (edge g293) roots030184681v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g293) roots030184681v1o g297 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184681v1on3e0)

theorem case030184681v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184681v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g292) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g292)) (p:=6) (edge g299) roots030184681v6o 1
    ⟨label030184681v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g299) roots030184681v6o (by exact @boundg299)
    (by omega) (by decide) (fun h => by exact @short030184681v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184681v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184683v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184683v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g315) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g315)) (p:=6) (edge g316) roots030184683v6o 1
    ⟨label030184683v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=1+r) (t:=t) (extra:=extra) (edge g316) roots030184683v6o (by exact @boundg316)
    (by omega) (by decide) (fun h => by exact @short030184683v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184683v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184690v1o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184690v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g332) roots030184690v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v1on3 R ht (by omega)

theorem short030184690v6o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184690v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g339) roots030184690v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184690v6on3 R ht (by omega)

theorem short030184692v6o (j ext : ℕ) (h : 13+j<18) (ok : prunedExtra030184692v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g345) roots030184692v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184692v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184692v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184692v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184692v6on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184692v6on4 R ht (by omega)

noncomputable def site030184698v1o : PendantPivot.Record :=
  ⟨"c16-030184698",g353,1,true,0,prunedExtra030184698v1o,fun r t extra h ok => by exact @case030184698v1o r t extra h ok⟩

theorem case030184700v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184700v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g372) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g372)) (p:=1) (edge g373) roots030184700v1o 1
    ⟨label030184700v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g373) roots030184700v1o (by exact @boundg373)
    (by omega) (by decide) (fun h => by exact @short030184700v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184700v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184707v6o : PendantPivot.Record :=
  ⟨"c16-030184707",g377,6,true,0,prunedExtra030184707v6o,fun r t extra h ok => by exact @case030184707v6o r t extra h ok⟩

theorem pruned030184714v1on2 : Universal (PendantPivot.Forward (edge g417) roots030184714v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g417) roots030184714v1o g425 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184714v1on2e0)

theorem fixed030184714v6on2e0 : Universal (edge g433) 32 :=
  LeafCertificates.relabel g433 g425 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184714v1on2e0) (by decide)

theorem fixed030184714v11on2e0 : Universal (edge g437) 32 :=
  LeafCertificates.relabel g437 g425 ([0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184714v1on2e0) (by decide)

theorem fixed030184716v1on3e0 : Universal (edge g443) 32 :=
  LeafCertificates.relabel g443 g425 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184714v1on2e0) (by decide)

theorem case030184716v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184716v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g438) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g438)) (p:=6) (edge g444) roots030184716v6o 1
    ⟨label030184716v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g444) roots030184716v6o (by exact @boundg444)
    (by omega) (by decide) (fun h => by exact @short030184716v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184716v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg459 : Universal (edge g459) 16 :=
  LeafCertificates.relabel g459 g444 ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 6, 7, 8]).get false (by decide) (by decide) (by exact @boundg444) (by decide)

theorem case030184721v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184721v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g462) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g462)) (p:=1) (edge g463) roots030184721v1o 2
    ⟨label030184721v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g463) roots030184721v1o (by exact @boundg463)
    (by omega) (by decide) (fun h => by exact @short030184721v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184721v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg468 : Universal (edge g468) 16 :=
  LeafCertificates.relabel g468 g463 ([0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg463) (by decide)

noncomputable def site030184721v11o : PendantPivot.Record :=
  ⟨"c16-030184721",g462,11,true,0,prunedExtra030184721v11o,fun r t extra h ok => by exact @case030184721v11o r t extra h ok⟩

theorem case030184722v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184722v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g481) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g481)) (p:=1) (edge g482) roots030184722v1o 2
    ⟨label030184722v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g482) roots030184722v1o (by exact @boundg482)
    (by omega) (by decide) (fun h => by exact @short030184722v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184722v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg489 : Universal (edge g489) 16 :=
  LeafCertificates.relabel g489 g482 ([0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg482) (by decide)

noncomputable def site131402546v7o : PendantPivot.Record :=
  ⟨"c16-131402546",g497,7,true,0,prunedExtra131402546v7o,fun r t extra h ok => by exact @case131402546v7o r t extra h ok⟩

theorem short131402672v2i (j ext : ℕ) (h : 13+j<18) (ok : prunedExtra131402672v2i j≤ext) :
    Universal (PendantPivot.Forward (edge g531) roots131402672v2i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402672v2in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402672v2in1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402672v2in2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402672v2in3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned131402672v2in4 R ht (by omega)

theorem case213639142v3o (r t extra : ℕ) (_margin : 1≤r+2*t+extra) (ok : prunedExtra213639142v3o t≤extra) :
    Universal (PendantPivot.Growth (edge g552) 3 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g552)) (p:=3) (edge g553) roots213639142v3o 2
    ⟨label213639142v3o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=18) (a:=2+r) (t:=t) (extra:=extra) (edge g553) roots213639142v3o (by exact @boundg553)
    (by omega) (by decide) (fun h => by exact @short213639142v3o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots213639142v3o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem pruned224216674v1in2 : Universal (PendantPivot.Forward (edge g628) roots224216674v1i 2) 30 :=
  PendantPivot.pruned_certificate (edge g628) roots224216674v1i g639 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed224216674v1in2e0)

def g665p2 : Rule (edge g665) :=
  labelled_rule g665 g667 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 0 (by exact @boundg667) (by exact @boundg14) (by decide) (by decide)

def g677p8 : Rule (edge g677) :=
  labelled_rule g677 g681 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @boundg681) (by exact @boundg14) (by decide) (by decide)

def g697p13 : Rule (edge g697) :=
  labelled_rule g697 g702 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inr ()), .inl 13]).get
    21 0 (by exact @boundg702) (by exact @boundg14) (by decide) (by decide)

theorem boundg731 : Universal (edge g731) 20 :=
  ScoreSeed.by_scores ([g731p0, g731p5, g731p1, g731p2] : List (Rule (edge g731))).get 20 8 10 (by decide) middle46

theorem boundg783 : Universal (edge g783) 18 :=
  ScoreSeed.by_scores ([g783p0, g783p1, g783p7, g783p8] : List (Rule (edge g783))).get 18 8 12 (by decide) middle51

def g808p2 : Rule (edge g808) :=
  labelled_rule g808 g812 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @boundg812) (by exact @boundg14) (by decide) (by decide)

theorem boundg841 : Universal (edge g841) 20 :=
  ScoreSeed.by_scores ([g841p0, g841p5, g841p2, g841p1] : List (Rule (edge g841))).get 20 9 12 (by decide) middle57

def g859p2 : Rule (edge g859) :=
  labelled_rule g859 g861 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg861) (by exact @boundg14) (by decide) (by decide)

theorem boundg875 : Universal (edge g875) 18 :=
  ScoreSeed.by_scores ([g875p0, g875p6, g875p2, g875p1] : List (Rule (edge g875))).get 18 8 12 (by decide) (PortOrder.turn_middle (D:=edge g875) (E:=edge g876) (by decide) middle60 (by decide))

theorem boundg901 : Universal (edge g901) 18 :=
  ScoreSeed.by_scores ([g901p0, g901p5, g901p1, g901p11] : List (Rule (edge g901))).get 18 8 11 (by decide) middle65

def g907p2 : Rule (edge g907) :=
  labelled_rule g907 g910 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 0 (by exact @boundg910) (by exact @boundg14) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

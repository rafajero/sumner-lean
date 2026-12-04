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
import Sumner_PendantPiecesLayer03x01
import Sumner_PendantPiecesLayer03x02
import Sumner_PendantPiecesLayer03x03
import Sumner_PendantPiecesLayer04x01
import Sumner_PendantPiecesLayer04x02
import Sumner_PendantPiecesLayer05x01
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer10x01
import Sumner_PendantPiecesLayer10x02
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem short028385236v0o (j ext : ℕ) (h : 14+j<16) (ok : prunedExtra028385236v0o j≤ext) :
    Universal (PendantPivot.Forward (edge g11) roots028385236v0o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385236v0on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned028385236v0on1 R ht (by omega)

theorem short329254970v0i (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra329254970v0i j≤ext) :
    Universal (PendantPivot.Forward (edge g39) roots329254970v0i j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned329254970v0in0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned329254970v0in1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned329254970v0in2 R ht (by omega)

theorem case030184618v1o (r t extra : ℕ) (_margin : 3≤r+2*t+extra) (ok : prunedExtra030184618v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g87) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g87)) (p:=1) (edge g88) roots030184618v1o 2
    ⟨label030184618v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=20) (a:=2+r) (t:=t) (extra:=extra) (edge g88) roots030184618v1o (by exact @boundg88)
    (by omega) (by decide) (fun h => by exact @short030184618v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184618v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184620v1o (j ext : ℕ) (h : 14+j<20) (ok : prunedExtra030184620v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g121) roots030184620v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on4 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184620v1on5 R ht (by omega)

theorem case030184635v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184635v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g128) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g128)) (p:=1) (edge g129) roots030184635v1o 2
    ⟨label030184635v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g129) roots030184635v1o (by exact @boundg129)
    (by omega) (by decide) (fun h => by exact @short030184635v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184635v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184637v1o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184637v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g154) roots030184637v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184637v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184637v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184637v1on2 R ht (by omega)

theorem case030184648v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184648v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g158) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g158)) (p:=1) (edge g159) roots030184648v1o 2
    ⟨label030184648v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g159) roots030184648v1o (by exact @boundg159)
    (by omega) (by decide) (fun h => by exact @short030184648v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184648v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg175 : Universal (edge g175) 16 :=
  LeafCertificates.relabel g175 g159 ([0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg159) (by decide)

theorem case030184650v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184650v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g179) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g179)) (p:=1) (edge g180) roots030184650v1o 1
    ⟨label030184650v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g180) roots030184650v1o (by exact @boundg180)
    (by omega) (by decide) (fun h => by exact @short030184650v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184650v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184650v6o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184650v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g183) roots030184650v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184650v6on3 R ht (by omega)

theorem case030184652v6o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra030184652v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g201) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g201)) (p:=6) (edge g202) roots030184652v6o 2
    ⟨label030184652v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=19) (a:=2+r) (t:=t) (extra:=extra) (edge g202) roots030184652v6o (by exact @boundg202)
    (by omega) (by decide) (fun h => by exact @short030184652v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184652v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem pruned030184658v1on2 : Universal (PendantPivot.Forward (edge g224) roots030184658v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g224) roots030184658v1o g227 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184658v1on2e0)

theorem pruned030184658v6on2 : Universal (PendantPivot.Forward (edge g228) roots030184658v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g228) roots030184658v6o g231 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184658v6on2e0)

theorem short030184660v6o (j ext : ℕ) (h : 14+j<19) (ok : prunedExtra030184660v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g233) roots030184660v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184660v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184660v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184660v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184660v6on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184660v6on4 R ht (by omega)

theorem fixed030184666v1on2e0 : Universal (edge g246) 32 :=
  PortOrder.by_crossing ([g246p0, g246p1, g246p5, g246p10] : List (Rule (edge g246))).get ([a24] : List (PortOrder.Rule (edge g246))).get 32 16 (by decide) (by decide) (by decide)

theorem pruned030184668v1on4 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 4) 34 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g268 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184668v1on4e0)

theorem pruned030184668v1on5 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 5) 36 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g269 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17, 18]).get) (by decide) (by decide) (by exact @fixed030184668v1on5e0)

theorem pruned030184668v1on6 : Universal (PendantPivot.Forward (edge g262) roots030184668v1o 6) 38 :=
  PendantPivot.pruned_certificate (edge g262) roots030184668v1o g270 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17, 18, 19]).get) (by decide) (by decide) (by exact @fixed030184668v1on6e0)

theorem fixed030184679v1on2e0 : Universal (edge g278) 32 :=
  PortOrder.by_crossing ([g278p0, g278p1, g278p5, g278p10] : List (Rule (edge g278))).get ([a31] : List (PortOrder.Rule (edge g278))).get 32 16 (by decide) (by decide) (by decide)

theorem pruned030184679v6on3 : Universal (PendantPivot.Forward (edge g287) roots030184679v6o 3) 34 :=
  PendantPivot.pruned_certificate (edge g287) roots030184679v6o g291 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184679v6on3e0)

theorem pruned030184681v1on4 : Universal (PendantPivot.Forward (edge g293) roots030184681v1o 4) 34 :=
  PendantPivot.pruned_certificate (edge g293) roots030184681v1o g298 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed030184681v1on4e0)

theorem pruned030184681v6on2 : Universal (PendantPivot.Forward (edge g299) roots030184681v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g299) roots030184681v6o g306 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184681v6on2e0)

theorem pruned030184683v6on2 : Universal (PendantPivot.Forward (edge g316) roots030184683v6o 2) 32 :=
  PendantPivot.pruned_certificate (edge g316) roots030184683v6o g322 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184683v6on2e0)

theorem fixed030184690v1on3e0 : Universal (edge g338) 32 :=
  LeafCertificates.relabel g338 g306 ([0, 1, 7, 8, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 9, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184681v6on2e0) (by decide)

theorem fixed030184690v6on3e0 : Universal (edge g343) 32 :=
  LeafCertificates.relabel g343 g306 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184681v6on2e0) (by decide)

theorem fixed030184692v6on3e0 : Universal (edge g351) 32 :=
  LeafCertificates.relabel g351 g322 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 9, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184683v6on2e0) (by decide)

theorem short030184698v1o (j ext : ℕ) (h : 13+j<17) (ok : prunedExtra030184698v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g354) roots030184698v1o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184698v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184698v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184698v1on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184698v1on3 R ht (by omega)

theorem pruned030184700v1on2 : Universal (PendantPivot.Forward (edge g373) roots030184700v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g373) roots030184700v1o g376 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184700v1on2e0)

theorem case030184707v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184707v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g377) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g377)) (p:=1) (edge g378) roots030184707v1o 2
    ⟨label030184707v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g378) roots030184707v1o (by exact @boundg378)
    (by omega) (by decide) (fun h => by exact @short030184707v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184707v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg390 : Universal (edge g390) 16 :=
  LeafCertificates.relabel g390 g378 ([0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg378) (by decide)

theorem case030184709v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184709v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g394) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g394)) (p:=1) (edge g395) roots030184709v1o 1
    ⟨label030184709v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g395) roots030184709v1o (by exact @boundg395)
    (by omega) (by decide) (fun h => by exact @short030184709v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184709v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184709v6o : PendantPivot.Record :=
  ⟨"c16-030184709",g394,6,true,0,prunedExtra030184709v6o,fun r t extra h ok => by exact @case030184709v6o r t extra h ok⟩

theorem case030184713v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184713v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g409) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g409)) (p:=1) (edge g410) roots030184713v1o 1
    ⟨label030184713v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g410) roots030184713v1o (by exact @boundg410)
    (by omega) (by decide) (fun h => by exact @short030184713v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184713v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case030184713v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184713v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g409) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g409)) (p:=6) (edge g413) roots030184713v6o 1
    ⟨label030184713v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g413) roots030184713v6o (by exact @boundg413)
    (by omega) (by decide) (fun h => by exact @short030184713v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184713v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

def g425p10 : Rule (edge g425) :=
  labelled_rule g425 g19 g429 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13), .inr (.inl 14)]).get
    1 20 (by exact @boundg19) (by exact @boundg429) (by decide) (by decide)

theorem boundg445 : Universal (edge g445) 16 :=
  ScoreSeed.by_scores ([g445p6, g445p0, g445p4] : List (Rule (edge g445))).get 16 4 8 (by decide) middle20

theorem short030184721v6o (j ext : ℕ) (h : 13+j<16) (ok : prunedExtra030184721v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g468) roots030184721v6o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184721v6on2 R ht (by omega)

theorem boundg472 : Universal (edge g472) 16 :=
  combine_pieces g472 g473 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @boundg473) (by exact @boundg22) (by decide) (by decide)

theorem boundg483 : Universal (edge g483) 16 :=
  LeafCertificates.relabel g483 g473 ([0, 1, 4, 5, 2, 3, 6, 9, 10, 7, 8]).get false (by decide) (by decide) (by exact @boundg473) (by decide)

theorem case131402546v2o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra131402546v2o t≤extra) :
    Universal (PendantPivot.Growth (edge g497) 2 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g497)) (p:=2) (edge g498) roots131402546v2o 2
    ⟨label131402546v2o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g498) roots131402546v2o (by exact @boundg498)
    (by omega) (by decide) (fun h => by exact @short131402546v2o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots131402546v2o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg511 : Universal (edge g511) 16 :=
  LeafCertificates.relabel g511 g498 ([0, 1, 4, 5, 6, 7, 8, 2, 3, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @boundg498) (by decide)

noncomputable def site131402666v2i : PendantPivot.Record :=
  ⟨"c16-131402666",g515,2,false,0,prunedExtra131402666v2i,fun r t extra h ok => by exact @case131402666v2i r t extra h ok⟩

theorem case131402666v7i (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra131402666v7i t≤extra) :
    Universal (PendantPivot.Growth (edge g515) 7 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g515))) (p:=7) (edge g527) roots131402666v7i 2
    ⟨label131402666v7i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=15) (a:=2+r) (t:=t) (extra:=extra) (edge g527) roots131402666v7i (by exact @boundg527)
    (by omega) (by decide) (fun h => by exact @short131402666v7i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots131402666v7i.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem fixed131402672v2in3e0 : Universal (edge g539) 32 :=
  PortOrder.by_crossing ([g539p0, g539p1, g539p2, g539p5] : List (Rule (edge g539))).get ([a63] : List (PortOrder.Rule (edge g539))).get 32 16 (by decide) (by decide) (by decide)

theorem pruned213639142v3on1 : Universal (PendantPivot.Forward (edge g553) roots213639142v3o 1) 28 :=
  PendantPivot.pruned_certificate (edge g553) roots213639142v3o g559 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14]).get) (by decide) (by decide) (by exact @fixed213639142v3on1e0)

theorem pruned213639142v3on2 : Universal (PendantPivot.Forward (edge g553) roots213639142v3o 2) 30 :=
  PendantPivot.pruned_certificate (edge g553) roots213639142v3o g569 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15]).get) (by decide) (by decide) (by exact @fixed213639142v3on2e0)

theorem pruned213639142v3on3 : Universal (PendantPivot.Forward (edge g553) roots213639142v3o 3) 32 :=
  PendantPivot.pruned_certificate (edge g553) roots213639142v3o g578 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed213639142v3on3e0)

theorem pruned213639142v3on4 : Universal (PendantPivot.Forward (edge g553) roots213639142v3o 4) 34 :=
  PendantPivot.pruned_certificate (edge g553) roots213639142v3o g597 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16, 17]).get) (by decide) (by decide) (by exact @fixed213639142v3on4e0)

def g639p8 : Rule (edge g639) :=
  labelled_rule g639 g640 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @boundg640) (by exact @boundg14) (by decide) (by decide)

def g667p2 : Rule (edge g667) :=
  labelled_rule g667 g670 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @boundg670) (by exact @boundg14) (by decide) (by decide)

def g681p8 : Rule (edge g681) :=
  labelled_rule g681 g684 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg684) (by exact @boundg14) (by decide) (by decide)

def g702p2 : Rule (edge g702) :=
  labelled_rule g702 g684 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @boundg684) (by exact @boundg14) (by decide) (by decide)

theorem boundg736 : Universal (edge g736) 17 :=
  ScoreSeed.by_scores ([g736p0, g736p4, g736p2] : List (Rule (edge g736))).get 17 7 9 (by decide) middle47

theorem fixed226798826v0on0e0 : Universal (edge g759) 28 :=
  by_window ([g759p8, g759p2] : List (Rule (edge g759))).get 28 13 0 (by decide) (by decide)

theorem boundg786 : Universal (edge g786) 16 :=
  by_window ([g786p1, g786p7, g786p2] : List (Rule (edge g786))).get 16 8 0 (by decide) (by decide)

def g812p6 : Rule (edge g812) :=
  labelled_rule g812 g813 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 4 (by exact @boundg813) (by exact @boundg45) (by decide) (by decide)

def g812p2 : Rule (edge g812) :=
  labelled_rule g812 g816 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @boundg816) (by exact @boundg14) (by decide) (by decide)

def g832p6 : Rule (edge g832) :=
  labelled_rule g832 g835 g45 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 4 (by exact @boundg835) (by exact @boundg45) (by decide) (by decide)

theorem boundg845 : Universal (edge g845) 18 :=
  ScoreSeed.by_scores ([g845p0, g845p4, g845p1, g845p10] : List (Rule (edge g845))).get 18 8 11 (by decide) middle58

def g861p2 : Rule (edge g861) :=
  labelled_rule g861 g863 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 0 (by exact @boundg863) (by exact @boundg14) (by decide) (by decide)

theorem boundg878 : Universal (edge g878) 16 :=
  by_window ([g878p5, g878p1, g878p6] : List (Rule (edge g878))).get 16 8 0 (by decide) (by decide)

def g910p2 : Rule (edge g910) :=
  labelled_rule g910 g913 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @boundg913) (by exact @boundg14) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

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
import Sumner_PendantPiecesLayer05x02
import Sumner_PendantPiecesLayer06x01
import Sumner_PendantPiecesLayer06x02
import Sumner_PendantPiecesLayer06x03
import Sumner_PendantPiecesLayer07x01
import Sumner_PendantPiecesLayer07x02
import Sumner_PendantPiecesLayer08x01
import Sumner_PendantPiecesLayer08x02
import Sumner_PendantPiecesLayer09x01
import Sumner_PendantPiecesLayer09x02
import Sumner_PendantPiecesLayer09x03
import Sumner_PendantPiecesLayer11x01
import Sumner_PendantPiecesLayer12x01
import Sumner_PendantPiecesLayer13x01

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem case028385236v0o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra028385236v0o t≤extra) :
    Universal (PendantPivot.Growth (edge g10) 0 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g10)) (p:=0) (edge g11) roots028385236v0o 1
    ⟨label028385236v0o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g11) roots028385236v0o (by exact @boundg11)
    (by omega) (by decide) (fun h => by exact @short028385236v0o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots028385236v0o.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem case329254970v0i (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra329254970v0i t≤extra) :
    Universal (PendantPivot.Growth (edge g38) 0 false r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge g38))) (p:=0) (edge g39) roots329254970v0i 2
    ⟨label329254970v0i,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g39) roots329254970v0i (by exact @boundg39)
    (by omega) (by decide) (fun h => by exact @short329254970v0i t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots329254970v0i.card=2 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184618v1o : PendantPivot.Record :=
  ⟨"c16-030184618",g87,1,true,3,prunedExtra030184618v1o,fun r t extra h ok => by exact @case030184618v1o r t extra h ok⟩

theorem case030184620v1o (r t extra : ℕ) (_margin : 2≤r+2*t+extra) (ok : prunedExtra030184620v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g120) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g120)) (p:=1) (edge g121) roots030184620v1o 1
    ⟨label030184620v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=20) (a:=1+r) (t:=t) (extra:=extra) (edge g121) roots030184620v1o (by exact @boundg121)
    (by omega) (by decide) (fun h => by exact @short030184620v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184620v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184635v1o : PendantPivot.Record :=
  ⟨"c16-030184635",g128,1,true,0,prunedExtra030184635v1o,fun r t extra h ok => by exact @case030184635v1o r t extra h ok⟩

theorem case030184637v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184637v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g153) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g153)) (p:=1) (edge g154) roots030184637v1o 1
    ⟨label030184637v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=1+r) (t:=t) (extra:=extra) (edge g154) roots030184637v1o (by exact @boundg154)
    (by omega) (by decide) (fun h => by exact @short030184637v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184637v1o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184648v1o : PendantPivot.Record :=
  ⟨"c16-030184648",g158,1,true,0,prunedExtra030184648v1o,fun r t extra h ok => by exact @case030184648v1o r t extra h ok⟩

theorem case030184648v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184648v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g158) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g158)) (p:=6) (edge g175) roots030184648v6o 2
    ⟨label030184648v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g175) roots030184648v6o (by exact @boundg175)
    (by omega) (by decide) (fun h => by exact @short030184648v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184648v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184650v1o : PendantPivot.Record :=
  ⟨"c16-030184650",g179,1,true,0,prunedExtra030184650v1o,fun r t extra h ok => by exact @case030184650v1o r t extra h ok⟩

theorem case030184650v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184650v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g179) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g179)) (p:=6) (edge g183) roots030184650v6o 2
    ⟨label030184650v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g183) roots030184650v6o (by exact @boundg183)
    (by omega) (by decide) (fun h => by exact @short030184650v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184650v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184652v6o : PendantPivot.Record :=
  ⟨"c16-030184652",g201,6,true,2,prunedExtra030184652v6o,fun r t extra h ok => by exact @case030184652v6o r t extra h ok⟩

theorem short030184658v1o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184658v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g224) roots030184658v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v1on2 R ht (by omega)

theorem short030184658v6o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184658v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g228) roots030184658v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184658v6on2 R ht (by omega)

theorem case030184660v6o (r t extra : ℕ) (_margin : 1≤r+2*t+extra) (ok : prunedExtra030184660v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g232) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g232)) (p:=6) (edge g233) roots030184660v6o 1
    ⟨label030184660v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=19) (a:=1+r) (t:=t) (extra:=extra) (edge g233) roots030184660v6o (by exact @boundg233)
    (by omega) (by decide) (fun h => by exact @short030184660v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184660v6o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem pruned030184666v1on2 : Universal (PendantPivot.Forward (edge g240) roots030184666v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g240) roots030184666v1o g246 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184666v1on2e0)

theorem fixed030184668v1on3e0 : Universal (edge g267) 32 :=
  LeafCertificates.relabel g267 g246 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184666v1on2e0) (by decide)

theorem pruned030184679v1on2 : Universal (PendantPivot.Forward (edge g272) roots030184679v1o 2) 32 :=
  PendantPivot.pruned_certificate (edge g272) roots030184679v1o g278 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([15, 16]).get) (by decide) (by decide) (by exact @fixed030184679v1on2e0)

theorem fixed030184679v6on2e0 : Universal (edge g290) 32 :=
  LeafCertificates.relabel g290 g278 ([0, 1, 5, 6, 7, 8, 9, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184679v1on2e0) (by decide)

theorem fixed030184681v1on3e0 : Universal (edge g297) 32 :=
  LeafCertificates.relabel g297 g278 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16]).get false (by decide) (by decide) (by exact @fixed030184679v1on2e0) (by decide)

theorem short030184681v6o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184681v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g299) roots030184681v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184681v6on2 R ht (by omega)

theorem short030184683v6o (j ext : ℕ) (h : 14+j<18) (ok : prunedExtra030184683v6o j≤ext) :
    Universal (PendantPivot.Forward (edge g316) roots030184683v6o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184683v6on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184683v6on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184683v6on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184683v6on3 R ht (by omega)

theorem pruned030184690v1on3 : Universal (PendantPivot.Forward (edge g332) roots030184690v1o 3) 32 :=
  PendantPivot.pruned_certificate (edge g332) roots030184690v1o g338 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184690v1on3e0)

theorem pruned030184690v6on3 : Universal (PendantPivot.Forward (edge g339) roots030184690v6o 3) 32 :=
  PendantPivot.pruned_certificate (edge g339) roots030184690v6o g343 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184690v6on3e0)

theorem pruned030184692v6on3 : Universal (PendantPivot.Forward (edge g345) roots030184692v6o 3) 32 :=
  PendantPivot.pruned_certificate (edge g345) roots030184692v6o g351 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed030184692v6on3e0)

theorem case030184698v1o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184698v1o t≤extra) :
    Universal (PendantPivot.Growth (edge g353) 1 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g353)) (p:=1) (edge g354) roots030184698v1o 2
    ⟨label030184698v1o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=17) (a:=2+r) (t:=t) (extra:=extra) (edge g354) roots030184698v1o (by exact @boundg354)
    (by omega) (by decide) (fun h => by exact @short030184698v1o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184698v1o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem short030184700v1o (j ext : ℕ) (h : 14+j<17) (ok : prunedExtra030184700v1o j≤ext) :
    Universal (PendantPivot.Forward (edge g373) roots030184700v1o j) (2*(14+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184700v1on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184700v1on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned030184700v1on2 R ht (by omega)

noncomputable def site030184707v1o : PendantPivot.Record :=
  ⟨"c16-030184707",g377,1,true,0,prunedExtra030184707v1o,fun r t extra h ok => by exact @case030184707v1o r t extra h ok⟩

theorem case030184707v6o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184707v6o t≤extra) :
    Universal (PendantPivot.Growth (edge g377) 6 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g377)) (p:=6) (edge g390) roots030184707v6o 2
    ⟨label030184707v6o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g390) roots030184707v6o (by exact @boundg390)
    (by omega) (by decide) (fun h => by exact @short030184707v6o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184707v6o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site030184709v1o : PendantPivot.Record :=
  ⟨"c16-030184709",g394,1,true,0,prunedExtra030184709v1o,fun r t extra h ok => by exact @case030184709v1o r t extra h ok⟩

noncomputable def site030184713v1o : PendantPivot.Record :=
  ⟨"c16-030184713",g409,1,true,0,prunedExtra030184713v1o,fun r t extra h ok => by exact @case030184713v1o r t extra h ok⟩

noncomputable def site030184713v6o : PendantPivot.Record :=
  ⟨"c16-030184713",g409,6,true,0,prunedExtra030184713v6o,fun r t extra h ok => by exact @case030184713v6o r t extra h ok⟩

theorem fixed030184714v1on2e0 : Universal (edge g425) 32 :=
  PortOrder.by_crossing ([g425p0, g425p1, g425p5, g425p10] : List (Rule (edge g425))).get ([a50] : List (PortOrder.Rule (edge g425))).get 32 16 (by decide) (by decide) (by decide)

theorem boundg444 : Universal (edge g444) 16 :=
  combine_pieces g444 g445 g22 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @boundg445) (by exact @boundg22) (by decide) (by decide)

theorem boundg463 : Universal (edge g463) 16 :=
  combine_pieces g463 g445 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg445) (by exact @boundg55) (by decide) (by decide)

theorem case030184721v11o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra030184721v11o t≤extra) :
    Universal (PendantPivot.Growth (edge g462) 11 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g462)) (p:=11) (edge g472) roots030184721v11o 1
    ⟨label030184721v11o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=1+r) (t:=t) (extra:=extra) (edge g472) roots030184721v11o (by exact @boundg472)
    (by omega) (by decide) (fun h => by exact @short030184721v11o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots030184721v11o.card=4 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

theorem boundg482 : Universal (edge g482) 16 :=
  combine_pieces g482 g483 g55 ([.inl 0, .inr 0, .inr 1, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @boundg483) (by exact @boundg55) (by decide) (by decide)

noncomputable def site131402546v2o : PendantPivot.Record :=
  ⟨"c16-131402546",g497,2,true,0,prunedExtra131402546v2o,fun r t extra h ok => by exact @case131402546v2o r t extra h ok⟩

theorem case131402546v7o (r t extra : ℕ) (_margin : 0≤r+2*t+extra) (ok : prunedExtra131402546v7o t≤extra) :
    Universal (PendantPivot.Growth (edge g497) 7 true r t) (29+2*r+2*t+extra) := by
  apply PendantPivot.labelled (D:=(edge g497)) (p:=7) (edge g511) roots131402546v7o 2
    ⟨label131402546v7o,by decide⟩ rfl (by decide)
  intro V _ R ht size
  exact PendantPivot.at_counts (B:=16) (a:=2+r) (t:=t) (extra:=extra) (edge g511) roots131402546v7o (by exact @boundg511)
    (by omega) (by decide) (fun h => by exact @short131402546v7o t extra h ok)
    (fun _ => by rw [Fintype.card_fin,show roots131402546v7o.card=3 by decide]; omega) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def site131402666v7i : PendantPivot.Record :=
  ⟨"c16-131402666",g515,7,false,0,prunedExtra131402666v7i,fun r t extra h ok => by exact @case131402666v7i r t extra h ok⟩

theorem pruned131402672v2in3 : Universal (PendantPivot.Forward (edge g531) roots131402672v2i 3) 32 :=
  PendantPivot.pruned_certificate (edge g531) roots131402672v2i g539 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get) ([14, 15, 16]).get) (by decide) (by decide) (by exact @fixed131402672v2in3e0)

theorem short213639142v3o (j ext : ℕ) (h : 13+j<18) (ok : prunedExtra213639142v3o j≤ext) :
    Universal (PendantPivot.Forward (edge g553) roots213639142v3o j) (2*(13+j)+ext) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · change 0≤ext at ok; intro V _ R ht size; exact pruned213639142v3on0 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned213639142v3on1 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned213639142v3on2 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned213639142v3on3 R ht (by omega)
  · change 0≤ext at ok; intro V _ R ht size; exact pruned213639142v3on4 R ht (by omega)

theorem fixed224216674v1in2e0 : Universal (edge g639) 30 :=
  PortOrder.by_crossing ([g639p8] : List (Rule (edge g639))).get ([a70] : List (PortOrder.Rule (edge g639))).get 30 15 (by decide) (by decide) (by decide)

theorem boundg667 : Universal (edge g667) 18 :=
  by_window ([g667p7, g667p1, g667p2] : List (Rule (edge g667))).get 18 9 0 (by decide) (by decide)

theorem boundg681 : Universal (edge g681) 22 :=
  ScoreSeed.by_scores ([g681p0, g681p7, g681p8] : List (Rule (edge g681))).get 22 10 14 (by decide) middle38

theorem boundg702 : Universal (edge g702) 21 :=
  by_window ([g702p1, g702p8, g702p2] : List (Rule (edge g702))).get 21 10 0 (by decide) (by decide)

def g731p2 : Rule (edge g731) :=
  labelled_rule g731 g736 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 0 (by exact @boundg736) (by exact @boundg14) (by decide) (by decide)

theorem pruned226798826v0on0 : Universal (PendantPivot.Forward (edge g758) roots226798826v0o 0) 28 :=
  PendantPivot.pruned_certificate (edge g758) roots226798826v0o g759 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]).get) ([]).get) (by decide) (by decide) (by exact @fixed226798826v0on0e0)

def g783p8 : Rule (edge g783) :=
  labelled_rule g783 g786 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg786) (by exact @boundg14) (by decide) (by decide)

theorem boundg812 : Universal (edge g812) 24 :=
  by_window ([g812p6, g812p2, g812p1] : List (Rule (edge g812))).get 24 11 0 (by decide) (by decide)

def g841p2 : Rule (edge g841) :=
  labelled_rule g841 g845 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @boundg845) (by exact @boundg14) (by decide) (by decide)

theorem boundg861 : Universal (edge g861) 19 :=
  by_window ([g861p6, g861p1, g861p2] : List (Rule (edge g861))).get 19 9 0 (by decide) (by decide)

def g875p2 : Rule (edge g875) :=
  labelled_rule g875 g878 g14 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 0 (by exact @boundg878) (by exact @boundg14) (by decide) (by decide)

def g901p11 : Rule (edge g901) :=
  labelled_rule g901 g878 g14 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11]).get
    16 0 (by exact @boundg878) (by exact @boundg14) (by decide) (by decide)

theorem boundg910 : Universal (edge g910) 24 :=
  ScoreSeed.by_scores ([g910p0, g910p6, g910p1, g910p2] : List (Rule (edge g910))).get 24 10 14 (by decide) middle67

end SumnerLocal.ThreeArmBounds.Pivot.PendantCases

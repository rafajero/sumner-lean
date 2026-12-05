import Sumner_RootSlackBounds

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup3
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open RootSlackBounds

theorem site30Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g232) 14 false r t)
      (.inl (.inl 14)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g232) 14 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13), .inl none, .inr 0]).get
  apply RootSlack.labelled (D:=(rev (edge g232))) (p:=14) (z:=0) (edge g203) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g203) 0 1 (by decide) (by decide)
    (B:=25) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg203)
    (RootSlack.without_certificate g203 1 g211 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg211))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site30 : RootSlack.Site :=
  ⟨"c16-223999531",g232,14,0,false,11,by exact @site30Proof⟩

theorem site31Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g235) 14 true r t)
      (.inl (.inl 14)) (.inl (.inl 0)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13), .inl none, .inr 0]).get
  apply RootSlack.labelled (D:=(edge g235)) (p:=14) (z:=0) (edge g233) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g233) 0 1 (by decide) (by decide)
    (B:=25) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg233)
    (RootSlack.without_certificate g233 1 g234 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg234))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site31 : RootSlack.Site :=
  ⟨"c16-223999673",g235,14,0,true,11,by exact @site31Proof⟩

theorem site32Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g248) 9 false r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g248) 9 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g248))) (p:=9) (z:=0) (edge g236) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g236) 0 1 (by decide) (by decide)
    (B:=25) (C:=17) (a:=1+r) (t:=t) (q:=q) (by exact @boundg236)
    (RootSlack.without_certificate g236 1 g246 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg246))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site32 : RootSlack.Site :=
  ⟨"c16-224006463",g248,9,0,false,11,by exact @site32Proof⟩

theorem site33Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g251) 9 false r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g251) 9 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g251))) (p:=9) (z:=0) (edge g249) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g249) 0 1 (by decide) (by decide)
    (B:=26) (C:=17) (a:=1+r) (t:=t) (q:=q) (by exact @pathsg249)
    (RootSlack.without_certificate g249 1 g250 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg250))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site33 : RootSlack.Site :=
  ⟨"c16-224006465",g251,9,0,false,12,by exact @site33Proof⟩

theorem site34Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g254) 9 false r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g254) 9 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g254))) (p:=9) (z:=0) (edge g252) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g252) 0 1 (by decide) (by decide)
    (B:=26) (C:=17) (a:=1+r) (t:=t) (q:=q) (by exact @pathsg252)
    (RootSlack.without_certificate g252 1 g253 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg253))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site34 : RootSlack.Site :=
  ⟨"c16-224006467",g254,9,0,false,12,by exact @site34Proof⟩

theorem site35Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 8+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g270) 9 true r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g270)) (p:=9) (z:=0) (edge g255) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g255) 0 11 (by decide) (by decide)
    (B:=22) (C:=19) (a:=1+r) (t:=t) (q:=q) (by exact @boundg255)
    (RootSlack.without_certificate g255 11 g258 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12]).get
      (by decide) (by decide) (by exact @boundg258))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site35 : RootSlack.Site :=
  ⟨"c16-224006564",g270,9,0,true,8,by exact @site35Proof⟩

theorem site36Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 9+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g277) 9 true r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g277)) (p:=9) (z:=0) (edge g271) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g271) 0 11 (by decide) (by decide)
    (B:=23) (C:=20) (a:=1+r) (t:=t) (q:=q) (by exact @boundg271)
    (RootSlack.without_certificate g271 11 g274 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12]).get
      (by decide) (by decide) (by exact @boundg274))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site36 : RootSlack.Site :=
  ⟨"c16-224006566",g277,9,0,true,9,by exact @site36Proof⟩

theorem site37Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g286) 9 true r t)
      (.inl (.inl 9)) (.inl (.inl 0)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl none, .inr 0, .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g286)) (p:=9) (z:=0) (edge g278) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g278) 0 10 (by decide) (by decide)
    (B:=25) (C:=21) (a:=1+r) (t:=t) (q:=q) (by exact @boundg278)
    (RootSlack.without_certificate g278 10 g281 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg281))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site37 : RootSlack.Site :=
  ⟨"c16-224006592",g286,9,0,true,11,by exact @site37Proof⟩

theorem site38Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g296) 13 false r t)
      (.inl (.inl 13)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g296) 13 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g296))) (p:=13) (z:=0) (edge g287) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g287) 0 1 (by decide) (by decide)
    (B:=25) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg287)
    (RootSlack.without_certificate g287 1 g291 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg291))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site38 : RootSlack.Site :=
  ⟨"c16-224296569",g296,13,0,false,11,by exact @site38Proof⟩

theorem site39Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g312) 2 true r t)
      (.inl (.inl 2)) (.inl (.inl 1)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl none, .inr 0, .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g312)) (p:=2) (z:=1) (edge g297) 1 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g297) 1 3 (by decide) (by decide)
    (B:=24) (C:=20) (a:=1+r) (t:=t) (q:=q) (by exact @boundg297)
    (RootSlack.without_certificate g297 3 g302 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg302))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site39 : RootSlack.Site :=
  ⟨"c16-226568060",g312,2,1,true,10,by exact @site39Proof⟩

end SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup3

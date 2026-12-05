import Sumner_RootSlackBounds

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup0
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open RootSlackBounds

theorem site00Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g9) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g9)) (p:=13) (z:=12) (edge g0) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g0) 12 1 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg0)
    (RootSlack.without_certificate g0 1 g4 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg4))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site00 : RootSlack.Site :=
  ⟨"c16-124399530",g9,13,12,true,12,by exact @site00Proof⟩

theorem site01Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g15) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g15)) (p:=13) (z:=12) (edge g10) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g10) 12 1 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg10)
    (RootSlack.without_certificate g10 1 g12 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg12))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site01 : RootSlack.Site :=
  ⟨"c16-124399546",g15,13,12,true,12,by exact @site01Proof⟩

theorem site02Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g25) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g25)) (p:=13) (z:=12) (edge g16) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g16) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg16)
    (RootSlack.without_certificate g16 1 g18 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg18))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site02 : RootSlack.Site :=
  ⟨"c16-124399626",g25,13,12,true,12,by exact @site02Proof⟩

theorem site03Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g34) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g34)) (p:=13) (z:=12) (edge g26) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g26) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg26)
    (RootSlack.without_certificate g26 1 g28 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg28))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site03 : RootSlack.Site :=
  ⟨"c16-124399642",g34,13,12,true,12,by exact @site03Proof⟩

theorem site04Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g42) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g42)) (p:=13) (z:=12) (edge g35) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g35) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg35)
    (RootSlack.without_certificate g35 1 g37 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg37))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site04 : RootSlack.Site :=
  ⟨"c16-124399674",g42,13,12,true,12,by exact @site04Proof⟩

theorem site05Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g48) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g48)) (p:=13) (z:=12) (edge g43) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g43) 12 1 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg43)
    (RootSlack.without_certificate g43 1 g47 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg47))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site05 : RootSlack.Site :=
  ⟨"c16-124399690",g48,13,12,true,12,by exact @site05Proof⟩

theorem site06Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g53) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g53)) (p:=13) (z:=12) (edge g49) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g49) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg49)
    (RootSlack.without_certificate g49 1 g52 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg52))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site06 : RootSlack.Site :=
  ⟨"c16-124399770",g53,13,12,true,12,by exact @site06Proof⟩

theorem site07Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g57) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g57)) (p:=13) (z:=12) (edge g54) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g54) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg54)
    (RootSlack.without_certificate g54 1 g56 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg56))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site07 : RootSlack.Site :=
  ⟨"c16-124399786",g57,13,12,true,12,by exact @site07Proof⟩

theorem site08Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g64) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g64)) (p:=13) (z:=12) (edge g58) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g58) 12 1 (by decide) (by decide)
    (B:=25) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg58)
    (RootSlack.without_certificate g58 1 g63 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg63))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site08 : RootSlack.Site :=
  ⟨"c16-124399818",g64,13,12,true,11,by exact @site08Proof⟩

theorem site09Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g73) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g73)) (p:=13) (z:=12) (edge g65) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g65) 12 2 (by decide) (by decide)
    (B:=24) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg65)
    (RootSlack.without_certificate g65 2 g66 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg66))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site09 : RootSlack.Site :=
  ⟨"c16-124400250",g73,13,12,true,10,by exact @site09Proof⟩

end SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup0

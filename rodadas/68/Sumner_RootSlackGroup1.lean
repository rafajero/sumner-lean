import Sumner_RootSlackBounds

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup1
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open RootSlackBounds

theorem site10Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g81) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g81)) (p:=13) (z:=12) (edge g74) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g74) 12 2 (by decide) (by decide)
    (B:=24) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg74)
    (RootSlack.without_certificate g74 2 g75 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg75))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site10 : RootSlack.Site :=
  ⟨"c16-124400266",g81,13,12,true,10,by exact @site10Proof⟩

theorem site11Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g88) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g88)) (p:=13) (z:=12) (edge g82) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g82) 12 2 (by decide) (by decide)
    (B:=24) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg82)
    (RootSlack.without_certificate g82 2 g83 ([0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg83))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site11 : RootSlack.Site :=
  ⟨"c16-124400298",g88,13,12,true,10,by exact @site11Proof⟩

theorem site12Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g97) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g97)) (p:=13) (z:=12) (edge g89) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g89) 12 3 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg89)
    (RootSlack.without_certificate g89 3 g90 ([0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg90))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site12 : RootSlack.Site :=
  ⟨"c16-124400314",g97,13,12,true,12,by exact @site12Proof⟩

theorem site13Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g110) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g110)) (p:=13) (z:=12) (edge g98) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g98) 12 11 (by decide) (by decide)
    (B:=24) (C:=14) (a:=1+r) (t:=t) (q:=q) (by exact @boundg98)
    (RootSlack.without_certificate g98 11 g101 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12]).get
      (by decide) (by decide) (by exact @boundg101))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site13 : RootSlack.Site :=
  ⟨"c16-124400346",g110,13,12,true,10,by exact @site13Proof⟩

theorem site14Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g123) 12 true r t)
      (.inl (.inl 12)) (.inl (.inl 11)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g123)) (p:=12) (z:=11) (edge g111) 11 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g111) 11 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg111)
    (RootSlack.without_certificate g111 1 g116 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg116))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site14 : RootSlack.Site :=
  ⟨"c16-124425554",g123,12,11,true,12,by exact @site14Proof⟩

theorem site15Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g131) 12 true r t)
      (.inl (.inl 12)) (.inl (.inl 11)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g131)) (p:=12) (z:=11) (edge g124) 11 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g124) 11 1 (by decide) (by decide)
    (B:=25) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg124)
    (RootSlack.without_certificate g124 1 g127 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg127))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site15 : RootSlack.Site :=
  ⟨"c16-124425566",g131,12,11,true,11,by exact @site15Proof⟩

theorem site16Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g136) 12 true r t)
      (.inl (.inl 12)) (.inl (.inl 11)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl none, .inr 0, .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g136)) (p:=12) (z:=11) (edge g132) 11 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g132) 11 1 (by decide) (by decide)
    (B:=25) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg132)
    (RootSlack.without_certificate g132 1 g135 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg135))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site16 : RootSlack.Site :=
  ⟨"c16-124425674",g136,12,11,true,11,by exact @site16Proof⟩

theorem site17Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g143) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g143)) (p:=13) (z:=12) (edge g137) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g137) 12 1 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg137)
    (RootSlack.without_certificate g137 1 g140 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg140))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site17 : RootSlack.Site :=
  ⟨"c16-125393073",g143,13,12,true,12,by exact @site17Proof⟩

theorem site18Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g153) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g153)) (p:=8) (z:=7) (edge g144) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g144) 7 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg144)
    (RootSlack.without_certificate g144 1 g146 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg146))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site18 : RootSlack.Site :=
  ⟨"c16-125393082",g153,8,7,true,12,by exact @site18Proof⟩

theorem site19Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g153) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g153)) (p:=13) (z:=12) (edge g154) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g154) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg154)
    (RootSlack.without_certificate g154 1 g155 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg155))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site19 : RootSlack.Site :=
  ⟨"c16-125393082",g153,13,12,true,12,by exact @site19Proof⟩

end SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup1

import Sumner_RootSlackBounds

namespace SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup2
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

open RootSlackBounds

theorem site20Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g162) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g162)) (p:=8) (z:=7) (edge g156) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g156) 7 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg156)
    (RootSlack.without_certificate g156 1 g158 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg158))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site20 : RootSlack.Site :=
  ⟨"c16-125393084",g162,8,7,true,12,by exact @site20Proof⟩

theorem site21Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g165) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g165)) (p:=13) (z:=12) (edge g163) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g163) 12 1 (by decide) (by decide)
    (B:=26) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg163)
    (RootSlack.without_certificate g163 1 g164 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg164))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site21 : RootSlack.Site :=
  ⟨"c16-125393209",g165,13,12,true,12,by exact @site21Proof⟩

theorem site22Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g169) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g169)) (p:=8) (z:=7) (edge g166) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g166) 7 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg166)
    (RootSlack.without_certificate g166 1 g168 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg168))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site22 : RootSlack.Site :=
  ⟨"c16-125393218",g169,8,7,true,12,by exact @site22Proof⟩

theorem site23Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g169) 13 true r t)
      (.inl (.inl 13)) (.inl (.inl 12)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl none, .inr 0, .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g169)) (p:=13) (z:=12) (edge g170) 12 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g170) 12 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg170)
    (RootSlack.without_certificate g170 1 g171 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg171))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site23 : RootSlack.Site :=
  ⟨"c16-125393218",g169,13,12,true,12,by exact @site23Proof⟩

theorem site24Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 12+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g175) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g175)) (p:=8) (z:=7) (edge g172) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g172) 7 1 (by decide) (by decide)
    (B:=26) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg172)
    (RootSlack.without_certificate g172 1 g174 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg174))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site24 : RootSlack.Site :=
  ⟨"c16-125393220",g175,8,7,true,12,by exact @site24Proof⟩

theorem site25Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g184) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g184)) (p:=8) (z:=7) (edge g176) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g176) 7 1 (by decide) (by decide)
    (B:=25) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg176)
    (RootSlack.without_certificate g176 1 g181 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg181))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site25 : RootSlack.Site :=
  ⟨"c16-125423854",g184,8,7,true,11,by exact @site25Proof⟩

theorem site26Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 10+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g189) 8 true r t)
      (.inl (.inl 8)) (.inl (.inl 7)) R (q+1) := by
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl none, .inr 0, .inl (some 8), .inl (some 9), .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(edge g189)) (p:=8) (z:=7) (edge g185) 7 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g185) 7 1 (by decide) (by decide)
    (B:=24) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg185)
    (RootSlack.without_certificate g185 1 g188 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg188))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    R ht (by rw [Fintype.card_fin]; omega)

def site26 : RootSlack.Site :=
  ⟨"c16-125423982",g189,8,7,true,10,by exact @site26Proof⟩

theorem site27Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g202) 10 false r t)
      (.inl (.inl 10)) (.inl (.inl 9)) R (q+1) := by
  apply RootSlack.reversed (edge g202) 10 9 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g202))) (p:=10) (z:=9) (edge g190) 9 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g190) 9 1 (by decide) (by decide)
    (B:=25) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg190)
    (RootSlack.without_certificate g190 1 g200 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg200))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site27 : RootSlack.Site :=
  ⟨"c16-131315999",g202,10,9,false,11,by exact @site27Proof⟩

theorem site28Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g212) 10 false r t)
      (.inl (.inl 10)) (.inl (.inl 9)) R (q+1) := by
  apply RootSlack.reversed (edge g212) 10 9 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl none, .inr 0, .inl (some 10), .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g212))) (p:=10) (z:=9) (edge g203) 9 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g203) 9 1 (by decide) (by decide)
    (B:=25) (C:=16) (a:=1+r) (t:=t) (q:=q) (by exact @boundg203)
    (RootSlack.without_certificate g203 1 g211 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg211))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site28 : RootSlack.Site :=
  ⟨"c16-131316019",g212,10,9,false,11,by exact @site28Proof⟩

theorem site29Proof {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (r t q : ℕ) (enough : 11+q ≤ t) (size : 28+2*r+2*t ≤ Fintype.card V) :
    RootSlack.RootOptions (PendantPivot.Growth (edge g231) 11 false r t)
      (.inl (.inl 11)) (.inl (.inl 0)) R (q+1) := by
  apply RootSlack.reversed (edge g231) 11 0 R r t (q+1)
  let placed : Fin 16 → Option (Fin 14) ⊕ Fin 1 := ([.inl (some 0), .inl (some 1), .inl (some 2), .inl (some 3), .inl (some 4), .inl (some 5), .inl (some 6), .inl (some 7), .inl (some 8), .inl (some 9), .inl (some 10), .inl none, .inr 0, .inl (some 11), .inl (some 12), .inl (some 13)]).get
  apply RootSlack.labelled (D:=(rev (edge g231))) (p:=11) (z:=0) (edge g213) 0 1
    ⟨placed,by decide⟩ (by decide) (by decide) (by decide)
  exact RootSlack.family (edge g213) 0 1 (by decide) (by decide)
    (B:=25) (C:=15) (a:=1+r) (t:=t) (q:=q) (by exact @boundg213)
    (RootSlack.without_certificate g213 1 g214 ([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get
      (by decide) (by decide) (by exact @boundg214))
    (by omega) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (rev R) (tournament_reverse ht) (by rw [Fintype.card_fin]; omega)

def site29 : RootSlack.Site :=
  ⟨"c16-131459831",g231,11,0,false,11,by exact @site29Proof⟩

end SumnerLocal.ThreeArmBounds.Pivot.RootSlackGroup2

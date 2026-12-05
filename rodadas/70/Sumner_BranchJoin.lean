import Sumner_ForkSavingsLabels

namespace SumnerLocal.ThreeArmBounds.Pivot.BranchJoin
open Finset MixedBrooms SinkExtension
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- Two forests attached to one pivot. Only the marked roots meet the pivot. -/
def Arc {A B : Type} (L : A → A → Prop) (D : B → B → Prop)
    (left : A → Prop) (right : B → Prop) : A ⊕ (B ⊕ Unit) → A ⊕ (B ⊕ Unit) → Prop
  | .inl u, .inl v => L u v
  | .inr (.inl u), .inr (.inl v) => D u v
  | .inl u, .inr (.inr _) => left u
  | .inr (.inr _), .inr (.inl v) => right v
  | _, _ => False

abbrev Padded {X : Type} (D : X → X → Prop) (r : ℕ) := ForestBudget.Split D (LeafTransfer.Empty (Fin r))

def roots {X : Type} (x : X) {r : ℕ} : X ⊕ Fin r → Prop
  | .inl u => u=x
  | .inr _ => True

abbrev Family {A W : Type} (L : A → A → Prop) (z : A) (F : W → W → Prop) (x : W) (r t : ℕ) :=
  Arc (Padded L r) (Padded F t) (roots z) (roots x)

/-- A forest and the isolated vertices that share its side of the pivot. -/
theorem pad_bound {X : Type} [Fintype X] {D : X → X → Prop} {B : ℕ} (cert : Universal D B)
    (r : ℕ) (fits : B ≤ Fintype.card X+r) : Universal (Padded D r) (Fintype.card X+r) := by
  intro V _ R ht size
  apply ForestBudget.pack (D:=D) (E:=LeafTransfer.Empty (Fin r)) (by exact @cert)
    (by simpa only [Fintype.card_fin] using @LeafTransfer.empty_bound (Fin r) _) R ht
  exact max_le (fits.trans size) size

theorem in_pool {X V : Type} [Fintype V] {D : X → X → Prop} {B : ℕ}
    (cert : Universal D B) (R : V → V → Prop) (ht : Tournament R) (S : Finset V) (room : B ≤ S.card) :
    ∃ f : X ↪ V, (∀ u v, D u v → R (f u) (f v)) ∧ ∀ u, f u ∈ S := by
  obtain ⟨g,ag⟩ := cert _ (induced ht S) (by rwa [Fintype.card_coe])
  exact ⟨g.trans (Function.Embedding.subtype _),ag,fun u => (g u).property⟩

theorem join {A B V : Type} {R : V → V → Prop} {L : A → A → Prop} {D : B → B → Prop}
    {left : A → Prop} {right : B → Prop} (p : V) (g : A ↪ V) (f : B ↪ V)
    (apart : ∀ i j, g i ≠ f j) (gp : ∀ i, g i ≠ p) (fp : ∀ j, f j ≠ p)
    (ga : ∀ i j, L i j → R (g i) (g j)) (fa : ∀ i j, D i j → R (f i) (f j))
    (into : ∀ i, left i → R (g i) p) (out : ∀ j, right j → R p (f j)) :
    Embeds (Arc L D left right) R := by
  let h := combine f (point p) (fun j _ => fp j)
  refine ⟨combine g h (by rintro i (j|_); exacts [apart i j,gp i]),?_⟩
  rintro (i|i|i) (j|j|j) e
  all_goals first | exact e.elim | exact ga _ _ e | exact fa _ _ e | exact into _ e | exact out _ e

theorem simple {A B V : Type} [Fintype V] {L : A → A → Prop} {D : B → B → Prop}
    {left : A → Prop} {right : B → Prop} {a b : ℕ} (lc : Universal L a) (dc : Universal D b)
    (R : V → V → Prop) (ht : Tournament R) (p : V)
    (hi : a ≤ (nb (rev R) p).card) (ho : b ≤ (nb R p).card) :
    Embeds (Arc L D left right) R := by
  obtain ⟨f,fa⟩ := at_vertex (D:=L) (E:=D) (by exact @lc) (by exact @dc) R ht p hi ho
  refine ⟨f,?_⟩
  rintro (i|i|i) (j|j|j) e
  all_goals first | exact e.elim | exact fa _ _ e | exact fa _ _ trivial

/-- First place the branch without its source in a common outgoing pool, then
fill unused successors with the outgoing leaves. Incoming labels avoid the source. -/
theorem borrowed {A W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    {L : A → A → Prop} {mark : A → Prop} {F : W → W → Prop} {x w : W}
    (nx : x ≠ w) (src : ∀ u, ¬F u w) {a C t : ℕ}
    (lc : Universal L a) (cut : Universal (RootSlack.Without F w) C)
    (R : V → V → Prop) (ht : Tournament R) {p y : V} (yp : R y p)
    (hi : a ≤ ((nb (rev R) p).erase y).card) (ho : Fintype.card W+t-1 ≤ (nb R p).card)
    (Q : Finset V) (qp : ∀ v ∈ Q, R p v) (qy : ∀ v ∈ Q, R y v) (room : C ≤ Q.card) :
    Embeds (Arc L (Padded F t) mark (roots x)) R := by
  classical
  obtain ⟨g,ga,gl⟩ := in_pool lc R ht ((nb (rev R) p).erase y) hi
  have gi i : R (g i) p := (mem_nb (rev R) _ _).mp (mem_erase.mp (gl i)).2
  obtain ⟨e,ea,el⟩ := in_pool cut R ht Q room
  have pe u := qp _ (el u)
  let O := nb R p \ univ.map e
  have cc : (univ.map e).card=Fintype.card W-1 := by
    rw [card_map,card_univ,Fintype.card_subtype_compl]; simp
  have pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
  have count := le_card_sdiff (univ.map e) (nb R p)
  obtain ⟨T,sub,ct⟩ := le_card_iff_exists_subset_card.mp (show t ≤ O.card by dsimp [O]; omega)
  let o := labels T ct
  have ol j := mem_sdiff.mp (sub (labels_mem T ct j))
  have po j : R p (o j) := (mem_nb R _ _).mp (ol j).1
  have yn (v : V) (h : R p v) : v ≠ y := fun eq => ((ht _ _).mp yp).2 (eq ▸ h)
  let f : W ↪ V := ⟨fun u => if h : u ≠ w then e ⟨u,h⟩ else y,by
    intro i j eq
    by_cases hi : i≠w <;> by_cases hj : j≠w
    · simp only [dif_pos hi,dif_pos hj] at eq; exact congrArg Subtype.val (e.injective eq)
    · simp only [dif_pos hi,dif_neg hj] at eq; exact (yn _ (pe ⟨i,hi⟩) eq).elim
    · simp only [dif_neg hi,dif_pos hj] at eq; exact (yn _ (pe ⟨j,hj⟩) eq.symm).elim
    · exact (not_ne_iff.mp hi).trans (not_ne_iff.mp hj).symm⟩
  have self : f w=y := dif_neg (fun h => h rfl)
  have rest (u : W) (hu : u≠w) : f u=e ⟨u,hu⟩ := dif_pos hu
  have fa i j (h : F i j) : R (f i) (f j) := by
    have hj : j≠w := fun eq => src i (eq ▸ h)
    rw [rest j hj]
    by_cases ii : i≠w
    · rw [rest i ii]; exact ea ⟨i,ii⟩ ⟨j,hj⟩ h
    · rw [not_ne_iff.mp ii,self]; exact qy _ (el _)
  let right := combine f o (by
    intro i j eq
    by_cases ii : i≠w
    · rw [rest i ii] at eq
      exact (ol j).2 (mem_map.mpr ⟨⟨i,ii⟩,mem_univ _,eq⟩)
    · rw [not_ne_iff.mp ii,self] at eq
      exact yn _ (po j) eq.symm)
  apply join p g right
  · rintro i (j|j) eq
    · change g i = f j at eq
      by_cases jj : j≠w
      · rw [rest j jj] at eq; exact ((ht _ _).mp (gi i)).2 (eq.symm ▸ pe ⟨j,jj⟩)
      · rw [not_ne_iff.mp jj,self] at eq; exact (mem_erase.mp (gl i)).1 eq
    · exact ((ht _ _).mp (gi i)).2 (eq.symm ▸ po j)
  · exact fun i => ((ht _ _).mp (gi i)).1
  · rintro (j|j)
    · change f j ≠ p
      by_cases jj : j≠w
      · rw [rest j jj]; exact ((ht _ _).mp (pe ⟨j,jj⟩)).1.symm
      · rw [not_ne_iff.mp jj,self]; exact ((ht _ _).mp yp).1
    · exact ((ht _ _).mp (po j)).1.symm
  · exact ga
  · rintro (i|i) (j|j) h <;> first | exact h.elim | exact fa i j h
  · exact fun i _ => gi i
  · rintro (j|j) h
    · change j=x at h
      subst j
      change R p (f x)
      rw [rest x nx]; exact pe _
    · exact po j

end SumnerLocal.ThreeArmBounds.Pivot.BranchJoin

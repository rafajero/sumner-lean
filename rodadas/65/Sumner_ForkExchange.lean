import Sumner_TwinSites

namespace SumnerLocal.ThreeArmBounds.Pivot.ForkExchange
open MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

/-- Keep every edge off the two tips, then attach both tips to the centre. -/
def Fork {X : Type} (D : X → X → Prop) (a b c : X) (sign : Bool) (x y : X) : Prop :=
  (D x y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ c ∧ y ≠ c) ∨
    (if sign then x=a ∧ (y=b ∨ y=c) else y=a ∧ (x=b ∨ x=c))

/-- All marked vertices are pendant neighbours on the same side of p. -/
structure Leaves {X : Type} (D : X → X → Prop) (p : X) (side : Bool) {k : ℕ} (l : Fin k ↪ X) : Prop where
  apart : ∀ i, p ≠ l i
  present : ∀ i, orient D side p (l i)
  only : ∀ i x y, D x y → (x=l i ∨ y=l i) →
    if side then x=p ∧ y=l i else x=l i ∧ y=p

private noncomputable def patch {X V : Type} {k : ℕ} (f : X ↪ V) (l : Fin k ↪ X) (g : Fin k ↪ V) (x : X) : V := by
  classical
  exact if h : ∃ i,l i=x then g h.choose else f x

private theorem patch_on {X V : Type} {k : ℕ} (f : X ↪ V) (l : Fin k ↪ X) (g : Fin k ↪ V) (i : Fin k) :
    patch f l g (l i)=g i := by
  classical
  unfold patch
  split
  · rename_i h; exact congrArg g (l.injective h.choose_spec)
  · rename_i h; exact (h ⟨i,rfl⟩).elim

private theorem patch_off {X V : Type} {k : ℕ} (f : X ↪ V) (l : Fin k ↪ X) (g : Fin k ↪ V) {x : X}
    (h : ∀ i,l i ≠ x) : patch f l g x=f x := by
  classical
  simp [patch,show ¬ ∃ i,l i=x from fun ⟨i,e⟩ => h i e]

/-- Reroute just the marked leaves. The two tips can use arbitrary free images.
Every other marked vertex must remain on the specified side of the old pivot. -/
theorem place {X V : Type} {k : ℕ} {D : X → X → Prop} {R : V → V → Prop} {p : X}
    {side sign : Bool} {l : Fin k ↪ X} (leaves : Leaves D p side l) (a b c : Fin k)
    (f : X ↪ V) (fa : ∀ x y,D x y → R (f x) (f y)) (g : Fin k ↪ V)
    (free : ∀ i x,(∀ j,l j ≠ x) → g i ≠ f x)
    (attached : ∀ i,i≠b → i≠c → orient R side (f p) (g i))
    (ab : orient R sign (g a) (g b)) (ac : orient R sign (g a) (g c)) :
    Embeds (Fork D (l a) (l b) (l c) sign) R := by
  classical
  let F := patch f l g
  have inside (i) : F (l i)=g i := patch_on .. 
  have off {x} (h : ∀ i,l i ≠ x) : F x=f x := patch_off f l g h
  have fp : F p=f p := off (fun i => (leaves.apart i).symm)
  have inj : Function.Injective F := by
    intro x y eq
    by_cases hx : ∃ i,l i=x
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : ∃ j,l j=y
      · obtain ⟨j,rfl⟩ := hy
        rw [inside,inside] at eq; exact congrArg l (g.injective eq)
      · push_neg at hy; rw [inside,off hy] at eq; exact (free i y hy eq).elim
    · push_neg at hx
      by_cases hy : ∃ j,l j=y
      · obtain ⟨j,rfl⟩ := hy; rw [off hx,inside] at eq; exact (free j x hx eq.symm).elim
      · push_neg at hy; rw [off hx,off hy] at eq; exact f.injective eq
  refine ⟨⟨F,inj⟩,?_⟩
  intro x y h
  change R (F x) (F y)
  rcases h with ⟨xy,xb,yb,xc,yc⟩ | fresh
  · by_cases touch : ∃ i,x=l i ∨ y=l i
    · obtain ⟨i,hi⟩ := touch
      have ib : i≠b := by rintro rfl; exact hi.elim xb yb
      have ic : i≠c := by rintro rfl; exact hi.elim xc yc
      have tip := leaves.only i x y xy hi
      have edge := attached i ib ic
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at tip <;>
        obtain ⟨rfl,rfl⟩ := tip <;> simpa only [inside,fp] using edge
    · rw [off (fun i e => touch ⟨i,Or.inl e.symm⟩),off (fun i e => touch ⟨i,Or.inr e.symm⟩)]
      exact fa x y xy
  · cases sign <;> simp only [Bool.false_eq_true,ite_false,ite_true] at fresh <;>
      rcases fresh with ⟨rfl,rfl|rfl⟩ <;> simp only [inside] <;> assumption

private theorem order4 (a b c : Fin 4) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ s : Fin 4 ↪ Fin 4,s 0=a ∧ s 1=b ∧ s 2=c := by
  have spare : ∀ a b c : Fin 4, ∃ d : Fin 4, d≠a ∧ d≠b ∧ d≠c := by decide
  obtain ⟨d,da,db,dc⟩ := spare a b c
  have nodup : ∀ a b c d : Fin 4,a≠b → a≠c → b≠c → d≠a → d≠b → d≠c →
      Function.Injective [a,b,c,d].get := by decide
  exact ⟨⟨[a,b,c,d].get,nodup a b c d ab ac bc da db dc⟩,rfl,rfl,rfl⟩

/-- In four tournament vertices a centre can be assigned two successors. -/
theorem four (R : Fin 4 → Fin 4 → Prop) (ht : Tournament R) :
    ∃ s : Fin 4 ↪ Fin 4,R (s 0) (s 1) ∧ R (s 0) (s 2) := by
  have take (a b c : Fin 4) (ab : R a b) (ac : R a c) (bc : b≠c) :
      ∃ s : Fin 4 ↪ Fin 4,R (s 0) (s 1) ∧ R (s 0) (s 2) := by
    obtain ⟨s,ha,hb,hc⟩ := order4 a b c ((ht _ _).mp ab).1 ((ht _ _).mp ac).1 bc
    exact ⟨s,by simpa only [ha,hb,hc] using And.intro ab ac⟩
  have pair (b c : Fin 4) (e : b≠c) (bz : R b 0) (cz : R c 0) :
      ∃ s : Fin 4 ↪ Fin 4,R (s 0) (s 1) ∧ R (s 0) (s 2) := by
    by_cases h : R b c
    · exact take b 0 c bz h ((ht _ _).mp cz).1.symm
    · exact take c 0 b cz ((ht _ _).mpr ⟨e.symm,h⟩) ((ht _ _).mp bz).1.symm
  by_cases a : R 0 1
  · by_cases b : R 0 2
    · exact take 0 1 2 a b (by decide)
    · by_cases c : R 0 3
      · exact take 0 1 3 a c (by decide)
      · exact pair 2 3 (by decide) ((ht _ _).mpr ⟨by decide,b⟩) ((ht _ _).mpr ⟨by decide,c⟩)
  · by_cases b : R 0 2
    · by_cases c : R 0 3
      · exact take 0 2 3 b c (by decide)
      · exact pair 1 3 (by decide) ((ht _ _).mpr ⟨by decide,a⟩) ((ht _ _).mpr ⟨by decide,c⟩)
    · exact pair 1 2 (by decide) ((ht _ _).mpr ⟨by decide,a⟩) ((ht _ _).mpr ⟨by decide,b⟩)

/-- Four interchangeable leaves suffice for either fork at the original bound. -/
theorem exchange {X : Type} {D : X → X → Prop} {p : X} {side : Bool} {l : Fin 4 ↪ X}
    (leaves : Leaves D p side l) (sign : Bool) {M : ℕ} (bound : Universal D M) :
    Universal (Fork D (l 0) (l 1) (l 2) sign) M := by
  intro V _ R ht size
  obtain ⟨f,fa⟩ := bound R ht size
  let z := l.trans f
  obtain ⟨s,s1,s2⟩ := four (fun i j => orient R sign (z i) (z j))
    (tournament_pull (orient_law ht sign) z.injective)
  apply place leaves 0 1 2 f fa (s.trans z) _ _ s1 s2
  · intro i x outside eq; exact outside (s i) (f.injective eq)
  · intro i _ _
    have h := leaves.present (s i)
    cases side <;> exact fa _ _ h

end SumnerLocal.ThreeArmBounds.Pivot.ForkExchange

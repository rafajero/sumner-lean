import Sumner_ForcedCycle13

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite
variable {H V : Type} {f g : H ↪ V} {x z : V}

/-- A transposed pair is a complete component. This identifies distinct cycles,
not only their separation from the open chain. -/
theorem transposition_labels (E : OneSite f g x z) (i j k : H)
    (ij : g i=f j) (ji : g j=f i) : E.label i=E.label k ↔ k=i ∨ k=j := by
  have t₁ : E.turn (some i)=some j := E.before.injective ((E.turn_spec _).trans ij)
  have t₂ : E.turn (some j)=some i := E.before.injective ((E.turn_spec _).trans ji)
  let member (a : Option H) := a=some i ∨ a=some j
  have stable {a b} (walk : EqvGen E.Step a b) : member a ↔ member b := by
    induction walk with
    | rel a b step =>
      have h : E.turn a=b := step
      constructor
      · rintro (rfl|rfl)
        · exact Or.inr (h.symm.trans t₁)
        · exact Or.inl (h.symm.trans t₂)
      · rintro (rfl|rfl)
        · exact Or.inr (E.turn.injective (h.trans t₂.symm))
        · exact Or.inl (E.turn.injective (h.trans t₁.symm))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  constructor
  · intro eq
    have hit := (stable ((E.part_eq_iff _ _).mp eq)).mp (Or.inl rfl)
    exact hit.imp Option.some.inj Option.some.inj
  · rintro (rfl|rfl)
    · rfl
    · exact (E.part_eq_iff _ _).mpr (EqvGen.rel _ _ t₁)

private theorem companion (E : OneSite f g x z) (i : H)
    (off : E.label i≠E.root) (moved : g i≠f i) :
    ∃ j, j≠i ∧ E.label j=E.label i ∧ g j≠f j := by
  cases h : E.turn (some i) with
  | none => exact False.elim (off ((E.part_eq_iff _ _).mpr (EqvGen.rel _ _ h)))
  | some j =>
    have tmp := E.turn_spec (some i)
    rw [h] at tmp
    have edge : f j=g i := tmp
    have diff : j≠i := fun e => moved (e ▸ edge.symm)
    exact ⟨j,diff,((E.part_eq_iff _ _).mpr (EqvGen.rel _ _ h)).symm,
      fun fixed => diff (g.injective (fixed.trans edge))⟩

/-- k different nontrivial cycles off a one-site chain need at least 2k+1
mobile labels: two per cycle and a separate label at the released endpoint. -/
theorem cycle_budget (E : OneSite f g x z) (mobile : Finset H)
    (covers : ∀ i, g i≠f i → i∈mobile) {k : ℕ} (rep : Fin k → H)
    (moved : ∀ a, g (rep a)≠f (rep a)) (off : ∀ a, E.label (rep a)≠E.root)
    (distinct : Function.Injective (fun a => E.label (rep a))) :
    2*k+1 ≤ mobile.card := by
  classical
  choose mate different same moves using fun a => companion E (rep a) (off a) (moved a)
  let pick (a : Fin k × Bool) := if a.2 then mate a.1 else rep a.1
  have label (a : Fin k × Bool) : E.label (pick a)=E.label (rep a.1) := by
    rcases a with ⟨i,_|_⟩
    · rfl
    · exact same i
  have pickMoves (a : Fin k × Bool) : g (pick a) ≠ f (pick a) := by
    rcases a with ⟨i,_|_⟩
    · exact moved i
    · exact moves i
  have inj : Function.Injective pick := by
    intro a b h
    have eq := distinct ((label a).symm.trans ((congrArg E.label h).trans (label b)))
    rcases a with ⟨i,s⟩
    rcases b with ⟨j,t⟩
    change i=j at eq
    subst j
    cases s <;> cases t
    · rfl
    · exact False.elim (different i h.symm)
    · exact False.elim (different i h)
    · rfl
  obtain ⟨u,hu⟩ := E.endpoints.1.1
  have root := E.open_ends.2.1 u hu
  have free : ∀ a, u≠pick a := by
    intro a h
    exact off a.1 ((label a).symm.trans (h ▸ root))
  let embed : Option (Fin k × Bool) → ↥mobile
    | none => ⟨u,covers u (fun h => E.endpoints.1.2 ⟨u,h.trans hu⟩)⟩
    | some a => ⟨pick a,covers _ (pickMoves a)⟩
  have good : Function.Injective embed := by
    rintro (_|a) (_|b) h
    · rfl
    · exact False.elim (free b (congrArg Subtype.val h))
    · exact False.elim (free a (congrArg Subtype.val h).symm)
    · exact congrArg some (inj (congrArg Subtype.val h))
  simpa [Fintype.card_option,Fintype.card_prod,Nat.mul_comm] using
    Fintype.card_le_of_injective embed good

/-- In particular a one-site repair on at most four mobile labels has at most
one nontrivial component off the chain. -/
theorem at_most_one_of_four (E : OneSite f g x z) (M : Finset H)
    (covers : ∀ i, g i≠f i → i∈M) (small : M.card≤4) {i j : H}
    (mi : g i≠f i) (mj : g j≠f j) (oi : E.label i≠E.root) (oj : E.label j≠E.root) :
    E.label i=E.label j := by
  classical
  by_contra ne
  let rep (a : Fin 2) : H := if a=0 then i else j
  have cases2 : ∀ a : Fin 2, a=0 ∨ a=1 := by decide
  have inj : Function.Injective (fun a => E.label (rep a)) := by
    intro a b h
    rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl
    · rfl
    · exact False.elim (ne h)
    · exact False.elim (ne h.symm)
    · rfl
  have bound := E.cycle_budget M covers rep
    (fun a => (cases2 a).elim (fun e => e ▸ mi) (fun e => e ▸ mj))
    (fun a => (cases2 a).elim (fun e => e ▸ oi) (fun e => e ▸ oj)) inj
  omega

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite

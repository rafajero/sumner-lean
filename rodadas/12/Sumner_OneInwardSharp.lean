import Sumner_OneInward
import Sumner_ReversedSharp

/-! A sharp example with a four-vertex top and the cyclic tournament from round 11. -/
namespace SumnerLocal.MixedBrooms.OneInward.Sharp
open Finset
abbrev Host (m : ℕ) := Fin 4 ⊕ Fin (2*m+1)

-- The transitive order on 0,1,2,3 with just the 0→3 edge reversed.
private def core (a b : Fin 4) : Prop :=
  (a < b ∧ (a ≠ 0 ∨ b ≠ 3)) ∨ (a = 3 ∧ b = 0)

noncomputable def joined (m : ℕ) (u v : Host m) : Prop :=
  Sum.elim (fun a => Sum.elim (core a) (fun _ => True) v)
    (fun a => Sum.elim (fun _ => False)
      (fun b => ReversedSpine.Sharp.joined m (.inr a) (.inr b)) v) u

theorem host_order (m : ℕ) : Fintype.card (Host m) = 2*(m+1)+3 := by
  simp [Host]; omega

theorem joined_tournament (m : ℕ) : Tournament (joined m) := by
  have top : Tournament core := by unfold Tournament core; decide
  intro u v
  cases u with
  | inl a =>
    cases v with
    | inl b => simpa [joined] using top a b
    | inr b => simp [joined]
  | inr a =>
    cases v with
    | inl b => simp [joined]
    | inr b =>
      simpa [joined] using ReversedSpine.Sharp.joined_tournament m (.inr a) (.inr b)

private theorem core_endpoint : ∀ p c x g : Fin 4, [p,c,x,g].Nodup →
    core p c → core p g → core x c → g = 3 := by
  unfold core
  decide

/-- The three upper vertices 0, 1 and 2 simultaneously fail as endpoints.
The outward-leaf count is k=m+1. -/
theorem three_bad (m : ℕ) (g : Fin 4) (bad : g ≠ 3) :
    ¬ At (joined m) (m+1) (fun _ => True) (.inl g) := by
  classical
  rintro ⟨p,c,x,nd,pc,pg,xc,_,_,_,_,L,cl,leaves⟩
  cases p with
  | inr _ => exact pg
  | inl p =>
    cases c with
    | inl c =>
      cases x with
      | inr _ => exact xc
      | inl x =>
        exact bad (core_endpoint p c x g (by simpa [List.nodup_cons] using nd) pc pg xc)
    | inr c =>
      -- Transfer the putative k leaves into the identical lower part of the
      -- round-11 obstruction and append its fixed upper vertices 0→1.
      have bottom (z : {z // z ∈ L}) : ∃ j : Fin (2*m+1), z.val = .inr j ∧
          ReversedSpine.Sharp.joined m (.inr c) (.inr j) := by
        have edge := (leaves z.val z.property).2.2.2.2.2
        cases eq : z.val with
        | inl i => rw [eq] at edge; exact False.elim edge
        | inr j => rw [eq] at edge; exact ⟨j,rfl,edge⟩
      choose idx repr edges using bottom
      let emb : {z // z ∈ L} ↪ ReversedSpine.Sharp.Host m :=
        ⟨fun z => .inr (idx z), by
          intro z w eq
          have same : idx z = idx w := Sum.inr.inj eq
          exact Subtype.ext ((repr z).trans ((congrArg Sum.inr same).trans (repr w).symm))⟩
      apply ReversedSpine.Sharp.upper_triangle_fails m 1
      refine ⟨trivial,.inl 0,.inr c,trivial,trivial,by simp [List.nodup_cons],trivial,
        by change (0+1)%3 = (1 : ℕ); decide,univ.map emb,by simpa using cl,?_⟩
      intro z hz
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      have edge := edges w
      have ne := ((ReversedSpine.Sharp.joined_tournament m _ _).mp edge).1.symm
      exact ⟨trivial,Sum.inr_ne_inl,ne,Sum.inr_ne_inl,edge⟩

/-- With zero outward leaves the same four-vertex core is already an obstruction. -/
theorem zero_obstruction : ∃ R : Fin 4 → Fin 4 → Prop, Tournament R ∧
    ∀ g : Fin 4, g ≠ 3 → ¬ At R 0 (fun _ => True) g := by
  refine ⟨core,by unfold Tournament core; decide,?_⟩
  rintro g bad ⟨p,c,x,nd,pc,pg,xc,_⟩
  exact bad (core_endpoint p c x g nd pc pg xc)

/-- PairGuarantee k N means that every host of order at least N admits
an embedding with g at one of any two distinct prescribed vertices. -/
def PairGuarantee (k N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (R : V → V → Prop), Tournament R → N ≤ Fintype.card V →
    ∀ a b : V, a ≠ b → At R k (fun _ => True) a ∨ At R k (fun _ => True) b

theorem exact_threshold (k N : ℕ) : PairGuarantee k N ↔ max 5 (2*k+4) ≤ N := by
  constructor
  · intro guarantee
    by_contra h
    cases k with
    | zero =>
      obtain ⟨R,ht,fail⟩ := zero_obstruction
      have size : N ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
      exact (guarantee (Fin 4) R ht size 0 1 (by decide)).elim
        (fail 0 (by decide)) (fail 1 (by decide))
    | succ m =>
      have size : N ≤ Fintype.card (Host m) := by rw [host_order]; omega
      have ne : ((Sum.inl 0 : Host m) ≠ .inl 1) :=
        fun e => (show (0 : Fin 4) ≠ 1 by decide) (Sum.inl.inj e)
      exact (guarantee (Host m) (joined m) (joined_tournament m) size _ _ ne).elim
        (three_bad m 0 (by decide)) (three_bad m 1 (by decide))
  · intro lower V _ R ht size a b ne
    exact all_but_one R ht k (le_trans lower size) a b ne

theorem one_each_threshold (N : ℕ) : PairGuarantee 1 N ↔ 6 ≤ N := by
  simpa using exact_threshold 1 N

end SumnerLocal.MixedBrooms.OneInward.Sharp

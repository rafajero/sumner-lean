import Sumner_PinnedExample87

namespace SumnerLocal.ThreeArmBounds.Pivot.Round88
open MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf

/-- A vacant replacement satisfying all incident arcs allows any non-root
vertex to release its old position for the last leaf. -/
theorem exchange {X V : Type} [Fintype X] [Fintype V]
    {D : X → X → Prop} {R : V → V → Prop} {p l : X} {v x : V}
    {b : Bool} {f : X ↪ V} (h : Rooted D R p v f) (lp : l ≠ p)
    (loopless : ¬D l l) (fresh : ∀ i, f i ≠ x)
    (incoming : ∀ i, D i l → R (f i) x) (outgoing : ∀ j, D l j → R x (f j))
    (gain : orient R b (f p) (f l)) :
    ∃ e : X ⊕ Fin 1 ↪ V, (∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j)) ∧
      e (.inr 0) = f l ∧ e (.inl l) = x ∧ ∀ i, i ≠ l → e (.inl i) = f i := by
  classical
  let g := f.trans (Equiv.swap (f l) x).toEmbedding
  have moved : g l = x := Equiv.swap_apply_left _ _
  have kept (i : X) (hi : i ≠ l) : g i = f i :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => hi (f.injective eq)) (fresh i)
  have root : Rooted D R p v g := by
    refine ⟨(kept p lp.symm).trans h.1, ?_⟩
    intro i j a
    by_cases il : i=l
    · subst i
      rw [moved, kept j (fun eq => loopless (eq ▸ a))]
      exact outgoing j a
    · by_cases jl : j=l
      · subst j; rw [kept i il, moved]; exact incoming i a
      · rw [kept i il, kept j jl]; exact h.2 i j a
  have vacant : f l ∈ LeafHall.free g := by
    apply (LeafHall.mem_free g _).mpr
    intro i eq
    by_cases il : i=l
    · subst i; exact fresh l (eq.symm.trans moved)
    · exact il (f.injective ((kept i il).symm.trans eq))
  obtain ⟨e,stays,last,ok⟩ := extend_at (b:=b) root vacant (by rw [kept p lp.symm]; exact gain)
  exact ⟨e,ok,last,(stays l).trans moved, fun i hi => (stays i).trans (kept i hi)⟩

/-- For a through-vertex a → l → c, a strict score advantage on the allowed
vacancies forces a single-core repair, with the root and all other labels fixed. -/
theorem path_score_gain {X V : Type} [Fintype X] [Fintype V]
    {D : X → X → Prop} {R : V → V → Prop} [DecidableRel R]
    {p l a c : X} {v : V} {b : Bool} {f : X ↪ V} (tour : Tournament R)
    (h : Rooted D R p v f) (lp : l ≠ p) (al : a ≠ l)
    (hin : ∀ i, D i l → i=a) (hout : ∀ j, D l j → j=c)
    (W : Finset V) (fresh : ∀ x ∈ W, ∀ i, f i ≠ x)
    (score : (W.filter (R (f c))).card < (W.filter (R (f a))).card)
    (gain : orient R b (f p) (f l)) :
    ∃ (x : V) (e : X ⊕ Fin 1 ↪ V), x ∈ W ∧
      (∀ i j, LeafTransfer.Add D p b 1 i j → R (e i) (e j)) ∧
      e (.inr 0) = f l ∧ e (.inl l) = x ∧ ∀ i, i ≠ l → e (.inl i) = f i := by
  have ns : ¬W.filter (R (f a)) ⊆ W.filter (R (f c)) :=
    fun sub => (Nat.not_lt_of_ge (Finset.card_le_card sub)) score
  obtain ⟨x, hx, miss⟩ := Finset.not_subset.mp ns
  obtain ⟨mem, ax⟩ := Finset.mem_filter.mp hx
  have xc := (tour x (f c)).mpr ⟨(fresh x mem c).symm,
    fun cx => miss (Finset.mem_filter.mpr ⟨mem,cx⟩)⟩
  obtain ⟨e, ok⟩ := exchange h lp (fun loop => al (hin l loop).symm) (fresh x mem)
    (fun i edge => hin i edge ▸ ax) (fun j edge => hout j edge ▸ xc) gain
  exact ⟨x,e,mem,ok⟩

open Round85.LastLeaf.Example Round86.SevenParents Round87.PinnedExample
private def dest (i : Fin 7) : Fin 32 := ([0,19,1,0,3,0,8] : List (Fin 32)).get i

/-- Each of the seven specific Hall-obstructed copies from R87 is repaired
at label 3 alone, with all three internal predecessors still reserved. -/
theorem repair_bad (i : Fin 7) :
    ∃ e : Fin 16 ⊕ Fin 1 ↪ Fin 32,
      (∀ j k, LeafTransfer.Add pruned 8 true 1 j k → R (e j) (e k)) ∧
      e (.inr 0) = badCopy i 3 ∧ e (.inl 3) = dest i ∧
      (∀ j, j ≠ 3 → e (.inl j) = badCopy i j) ∧
      ∀ z, high z → R z (badCopy i 8) → ∀ j, e j ≠ z := by
  have cert : ∀ t, (∀ j, badCopy t j ≠ dest t) ∧
      (∀ j, pruned j 3 → R (badCopy t j) (dest t)) ∧
      (∀ j, pruned 3 j → R (dest t) (badCopy t j)) ∧
      R (badCopy t 8) (badCopy t 3) ∧ ¬high (dest t) := by decide
  obtain ⟨free,inc,out,gain,low⟩ := cert i
  obtain ⟨e,ok,last,moved,kept⟩ := exchange (b:=true) (bad_profile i).1
    (by decide : (3 : Fin 16) ≠ 8) (by decide) free inc out gain
  refine ⟨e,ok,last,moved,kept,?_⟩
  intro z hz arc j
  have vacant := (LeafHall.mem_free _ _).mp ((bad_profile i).2.2.2 z hz arc)
  cases j with
  | inr k =>
    rw [show k=0 from Subsingleton.elim _ _,last]; exact vacant _
  | inl k =>
    by_cases eq : k=3
    · subst k; rw [moved]; exact fun eq => low (eq.symm ▸ hz)
    · rw [kept k eq]; exact vacant _

set_option linter.hashCommand false
#print axioms exchange
#print axioms path_score_gain
#print axioms repair_bad
end SumnerLocal.ThreeArmBounds.Pivot.Round88

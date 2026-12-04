import Sumner_DownForest

namespace SumnerLocal.ThreeArmBounds.Greedy
open Finset

/-- A finite initial segment of a cofinal collection of admissible positions. -/
theorem first_free (P : ℕ → Prop) (cofinal : ∀ lo, ∃ j, lo ≤ j ∧ P j) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ (∀ j ∈ S, P j) ∧
      ∀ u ∈ S, ∀ j < u, P j → j ∈ S := by
  classical
  induction k with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,sz,ok,down⟩ := ih
    have openSlot : ∃ j, P j ∧ j ∉ S := by
      obtain ⟨j,hj,good⟩ := cofinal (S.sup id + 1)
      exact ⟨j,good,fun m => by have h : j ≤ S.sup id := le_sup (f:=id) m; omega⟩
    let a := Nat.find openSlot
    have tip : P a ∧ a ∉ S := Nat.find_spec openSlot
    refine ⟨insert a S,by rw [card_insert_of_not_mem tip.2,sz],?_,?_⟩
    · intro j hj
      exact (mem_insert.mp hj).elim (fun e => e ▸ tip.1) (ok j)
    · intro u hu j ju good
      rcases mem_insert.mp hu with rfl|old
      · apply mem_insert_of_mem
        by_contra miss
        exact Nat.find_min openSlot ju ⟨good,miss⟩
      · exact mem_insert_of_mem (down _ old j ju good)

variable {X : Type} [Fintype X]

def Child (p : X → X) (r x y : X) := y ≠ r ∧ p y = x

/-- An event map. Later positions may be virtual, beyond the real host.
Saturation records who took an earlier available position. -/
structure Layout (p : X → X) (r : X) (E : ℕ → ℕ → Prop)
    (localRule : X → (X → ℕ) → Prop) (i : ℕ) where
  time : X ↪ ℕ
  root : time r = 0
  earlier : ∀ y, y ≠ r → time (p y) < time y
  fired : ∀ x, time x < i → localRule x time
  sat : ∀ x y, Child p r x y → time x < i → ∀ j, time x < j → j < time y → E (time x) j →
    ∃ z, time z = j ∧ time (p z) ≤ time x

/-- The local condition depends only on a parent and its children. -/
def Local (p : X → X) (r : X) (rule : X → (X → ℕ) → Prop) :=
  ∀ x (a b : X → ℕ), a x = b x → (∀ y, Child p r x y → a y = b y) → rule x a → rule x b

/-- On a prescribed set of available successors we can label the children
in a way that realizes the local condition. -/
def CanLabel (p : X → X) (r : X) (E : ℕ → ℕ → Prop) (rule : X → (X → ℕ) → Prop) : Prop := by
  classical
  exact ∀ x i (S : Finset ℕ), S.card = Fintype.card {y // Child p r x y} →
    (∀ j ∈ S, i < j ∧ E i j) →
    ∃ a : X → ℕ, Set.BijOn a {y | Child p r x y} (↑S : Set ℕ) ∧
      ∀ b : X → ℕ, b x = i → (∀ y, Child p r x y → b y = a y) → rule x b

theorem advance {p : X → X} {r : X} (pr : p r = r) {E : ℕ → ℕ → Prop}
    (endless : ∀ i lo, ∃ j, lo ≤ j ∧ E i j) {rule : X → (X → ℕ) → Prop}
    (locality : Local p r rule) (label : CanLabel p r E rule) {i : ℕ}
    (old : Layout p r E rule i) : Nonempty (Layout p r E rule (i+1)) := by
  classical
  let f := old.time
  by_cases event : ∃ x, f x = i
  · obtain ⟨x,atX⟩ := event
    let fixed (y : X) := y=r ∨ f (p y)<i
    let child (y : X) := Child p r x y
    have fixed_x : fixed x := by
      by_cases xroot : x=r
      · exact Or.inl xroot
      · exact Or.inr ((old.earlier x xroot).trans_eq atX)
    have apart (y : X) (c : child y) : ¬ fixed y := by
      obtain ⟨yr,px⟩ := c
      rintro (h|h)
      · exact yr h
      · rw [px,atX] at h; omega
    let used := (univ.filter fixed).image f
    let P (j : ℕ) := i<j ∧ E i j ∧ j ∉ used
    have cofinal (lo : ℕ) : ∃ j, lo ≤ j ∧ P j := by
      obtain ⟨j,large,edge⟩ := endless i (lo+i+used.sup id+1)
      exact ⟨j,by omega,by omega,edge,fun h => by
        have h' : j ≤ used.sup id := le_sup (f:=id) h; omega⟩
    obtain ⟨S,sc,avail,early⟩ := first_free P cofinal (Fintype.card {y // Child p r x y})
    obtain ⟨a,bij,ruleAt⟩ := label x i S sc (fun j hj => ⟨(avail j hj).1,(avail j hj).2.1⟩)
    let lim := i+used.sup id+S.sup id+1
    let g (y : X) : ℕ := if fixed y then f y else if child y then a y else lim+f y
    have stay {y} (h : fixed y) : g y = f y := if_pos h
    have moved {y} (h : child y) : g y = a y := by simp [g,apart y h,h]
    have late {y} (h : ¬ fixed y) (q : ¬ child y) : g y = lim + f y := by simp [g,h,q]
    have memU {y} (h : fixed y) : f y ∈ used := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    have memS {y} (h : child y) : a y ∈ S := bij.mapsTo h
    have fixed_bound {y} (h : fixed y) : f y < lim := by
      have t : f y ≤ used.sup id := le_sup (f:=id) (memU h)
      dsimp [lim]; omega
    have child_bound {y} (h : child y) : a y < lim := by
      have t : a y ≤ S.sup id := le_sup (f:=id) (memS h)
      dsimp [lim]; omega
    have new_time {y} (h : ¬ fixed y) : i < g y := by
      by_cases c : child y
      · rw [moved c]; exact (avail _ (memS c)).1
      · rw [late h c]; dsimp [lim]; omega
    have old_fixed {y} (h : f y ≤ i) : fixed y := by
      by_cases yroot : y=r
      · exact Or.inl yroot
      · exact Or.inr ((old.earlier _ yroot).trans_le h)
    have parent_fixed {y} (h : fixed y) : fixed (p y) := by
      rcases h with rfl|h
      · exact Or.inl pr
      · exact old_fixed h.le
    have inj : Function.Injective g := by
      intro u v same
      by_cases fu : fixed u <;> by_cases fv : fixed v
      · rw [stay fu,stay fv] at same; exact f.injective same
      · rw [stay fu] at same
        by_cases cv : child v
        · rw [moved cv] at same; exact False.elim ((avail _ (memS cv)).2.2 (same ▸ memU fu))
        · rw [late fv cv] at same; have := fixed_bound fu; omega
      · rw [stay fv] at same
        by_cases cu : child u
        · rw [moved cu] at same; exact False.elim ((avail _ (memS cu)).2.2 (same.symm ▸ memU fv))
        · rw [late fu cu] at same; have := fixed_bound fv; omega
      · by_cases cu : child u <;> by_cases cv : child v
        · rw [moved cu,moved cv] at same; exact bij.injOn cu cv same
        · rw [moved cu,late fv cv] at same; have := child_bound cu; omega
        · rw [late fu cu,moved cv] at same; have := child_bound cv; omega
        · rw [late fu cu,late fv cv] at same; exact f.injective (Nat.add_left_cancel same)
    have sx : g x = i := (stay fixed_x).trans atX
    refine ⟨⟨⟨g,inj⟩,(stay (Or.inl rfl)).trans old.root,?_,?_,?_⟩⟩
    · intro y yr
      change g (p y) < g y
      by_cases fy : fixed y
      · rw [stay fy,stay (parent_fixed fy)]; exact old.earlier _ yr
      by_cases cy : child y
      · rw [cy.2,sx]; exact new_time fy
      rw [late fy cy]
      by_cases fp : fixed (p y)
      · rw [stay fp]; have := fixed_bound fp; omega
      by_cases cp : child (p y)
      · rw [moved cp]; have := child_bound cp; omega
      rw [late fp cp]; exact Nat.add_lt_add_left (old.earlier _ yr) _
    · intro u hu
      change g u < i+1 at hu
      have fu : fixed u := by by_contra h; have := new_time h; omega
      rw [stay fu] at hu
      by_cases before : f u < i
      · apply locality u f g (stay fu).symm _ (old.fired _ before)
        intro y hy; exact (stay (Or.inr (hy.2 ▸ before))).symm
      · have ux : u=x := f.injective (by omega)
        subst u; exact ruleAt g sx (fun _ cy => moved cy)
    · intro u y cy hu j lo hi edge
      change g u < i+1 at hu
      change g u < j at lo
      change j < g y at hi
      change E (g u) j at edge
      have fu : fixed u := by by_contra h; have := new_time h; omega
      rw [stay fu] at hu lo edge
      by_cases before : f u < i
      · have fy : fixed y := Or.inr (cy.2 ▸ before)
        rw [stay fy] at hi
        obtain ⟨z,hit,par⟩ := old.sat u y cy before j lo hi edge
        have fz : fixed z := Or.inr (par.trans_lt before)
        exact ⟨z,(stay fz).trans hit,by change g (p z) ≤ g u; rw [stay (parent_fixed fz),stay fu]; exact par⟩
      · have ux : u=x := f.injective (by omega)
        subst u; rw [atX] at lo edge
        rw [moved cy] at hi
        by_cases oldHit : j ∈ used
        · obtain ⟨z,hz,hit⟩ := mem_image.mp oldHit
          have fz := (mem_filter.mp hz).2
          refine ⟨z,(stay fz).trans hit,?_⟩
          change g (p z) ≤ g x
          rw [stay (parent_fixed fz),sx]
          rcases fz with zr|par
          · rw [zr,pr]; exact old.root ▸ Nat.zero_le _
          · exact par.le
        · have js := early _ (memS cy) j hi ⟨lo,edge,oldHit⟩
          obtain ⟨z,cz,hit⟩ := bij.surjOn js
          exact ⟨z,(moved cz).trans hit,by change g (p z) ≤ g x; rw [cz.2]⟩
  · refine ⟨{old with fired := ?_, sat := ?_}⟩
    · intro x hx
      exact old.fired x (by have nx : old.time x ≠ i := fun e => event ⟨x,e⟩; omega)
    · intro x y cy hx
      exact old.sat x y cy (by have nx : old.time x ≠ i := fun e => event ⟨x,e⟩; omega)

theorem schedule {p : X → X} {r : X} (pr : p r = r) {E : ℕ → ℕ → Prop}
    (endless : ∀ i lo, ∃ j, lo ≤ j ∧ E i j) {rule : X → (X → ℕ) → Prop}
    (locality : Local p r rule) (label : CanLabel p r E rule)
    (start : X ↪ ℕ) (zero : start r=0) (ordered : ∀ y, y≠r → start (p y)<start y)
    (h : ℕ) : Nonempty (Layout p r E rule h) := by
  induction h with
  | zero => exact ⟨⟨start,zero,ordered,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ h ih => exact advance pr endless locality label ih.some

end SumnerLocal.ThreeArmBounds.Greedy

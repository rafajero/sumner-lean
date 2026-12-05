import Sumner_SevenSiteHost
import Sumner_PairPool

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite
open Finset Forced17 MixedBrooms.Attachment.Graft
open DirectionExamples (D)
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

noncomputable def C : Finset (Fin 32) := {0,1,7,8,9,10,11}
noncomputable def center : Finset (Fin 9) := {2,3,4,5,6}
noncomputable def ends : Finset (Fin 9) := {0,1,7,8}
noncomputable def four : Finset (Fin 8) := {0,1,5,6}

def Fixed (g : Fin 9 ↪ Fin 32) := ∀ i∈center, g i=start i
def available (v : Fin 32) := ∀ i∈center, start i≠v
noncomputable instance (v) : Decidable (available v) := by unfold available; infer_instance

private theorem geometry :
    (∀ v, available v → R 2 v ∨ R 6 v → v∈C) ∧
    (∀ x∈C, ∀ v, available v → R x v → v∈C) ∧
    (∀ i∈ends, i∉center) ∧
    (∀ i∈four, sign i=true ∧ (parent i=0 ∨ parent i=8)) := by decide

theorem ends_inside (g : Fin 9 ↪ Fin 32) (leg : TerminalPair.Legal D R g) (pin : Fixed g) :
    ∀ i∈ends, g i∈C := by
  have freeEnd (j : Fin 9) (hj : j∈ends) : available (g j) := by
    intro i hi eq
    exact geometry.2.2.1 j hj ((g.injective ((pin i hi).trans eq)) ▸ hi)
  have lock (i j : Fin 9) (hi : i∈center) (d : D i j) : R (start i) (g j) := by
    rw [← pin i hi]; exact leg i j d
  have one : g 1∈C := geometry.1 _ (freeEnd 1 (by decide)) (Or.inl (lock 2 1 (by decide) (by decide)))
  have seven : g 7∈C := geometry.1 _ (freeEnd 7 (by decide)) (Or.inr (lock 6 7 (by decide) (by decide)))
  have zero := geometry.2.1 _ one _ (freeEnd 0 (by decide)) (leg 1 0 (by decide))
  have eight := geometry.2.1 _ seven _ (freeEnd 8 (by decide)) (leg 7 8 (by decide))
  intro i hi
  have possibilities : ∀ i∈ends, i=0 ∨ i=1 ∨ i=7 ∨ i=8 := by decide
  rcases possibilities i hi with rfl|rfl|rfl|rfl <;> assumption

private noncomputable def pool (u : Fin 9 → Fin 32) : Finset (Fin 32) :=
  univ.filter (fun v => (∀ i, u i≠v) ∧ (R (u 0) v ∨ R (u 8) v))

private theorem cap (g : Fin 9 ↪ Fin 32) :
    rank (board R parent sign g) ≤ (pool g).card+4 := by
  classical
  have c := cover_bound (board R parent sign g) (univ \ four) (pool g) (by
    intro l outside v hv
    have inFour : l∈four := by by_contra no; exact outside (mem_sdiff.mpr ⟨mem_univ _,no⟩)
    obtain ⟨s,p⟩ := geometry.2.2.2 l inFour
    obtain ⟨free,arc⟩ := (mem_candidates _ _ _ _ _).mp hv
    refine mem_filter.mpr ⟨mem_univ _,(mem_free _ _).mp free,?_⟩
    rcases p with e|e
    · left; simpa [orient,s,e] using arc
    · right; simpa [orient,s,e] using arc)
  exact c.trans_eq (by rw [show (univ \ four).card=4 by decide])

/-- All four terminal labels may move arbitrarily. Their four outgoing
leaves must share at most three remaining sites of the seven-site set. -/
theorem four_mobile (g : Fin 9 ↪ Fin 32) (leg : TerminalPair.Legal D R g) (pin : Fixed g) :
    rank (board R parent sign g)≤7 := by
  classical
  have inside := ends_inside g leg pin
  have sub : ends.map g ⊆ C := by
    intro v hv; obtain ⟨i,hi,rfl⟩ := mem_map.mp hv; exact inside i hi
  have left : pool g ⊆ C \ ends.map g := by
    intro v hv
    obtain ⟨_,fresh,side⟩ := mem_filter.mp hv
    have ok : available v := fun i hi => (pin i hi) ▸ fresh i
    have cv : v∈C := side.elim (geometry.2.1 _ (inside 0 (by decide)) _ ok)
      (geometry.2.1 _ (inside 8 (by decide)) _ ok)
    exact mem_sdiff.mpr ⟨cv,fun used => by
      obtain ⟨i,_,eq⟩ := mem_map.mp used
      exact fresh i eq⟩
  have high := card_le_card left
  have sz := card_sdiff_add_card_eq_card sub
  rw [card_map,show ends.card=4 by decide,show C.card=7 by decide] at sz
  have := cap g
  omega

private def one (i : Fin 9) (z : Fin 32) (j : Fin 9) := if j=i then z else start j
private theorem single_pools : ∀ i z, (∀ j, j≠i → start j≠z) →
    (∀ a b, D a b → R (one i z a) (one i z b)) → (pool (one i z)).card≤3 := by decide

/-- No legal move of any single core label increases the initial rank. -/
theorem one_mobile (g : Fin 9 ↪ Fin 32) (leg : TerminalPair.Legal D R g) (i : Fin 9)
    (keep : ∀ j, j≠i → g j=start j) : rank (board R parent sign g)≤7 := by
  have eq : (g : Fin 9 → Fin 32)=one i (g i) := by
    funext j; by_cases h : j=i <;> simp [one,h,keep]
  have stable (j : Fin 9) (h : j≠i) : start j≠g i := fun e => h (g.injective ((keep j h).trans e))
  have arcs : ∀ a b, D a b → R (one i (g i) a) (one i (g i) b) := eq ▸ leg
  have small := single_pools i (g i) stable arcs
  have bound := cap g
  rw [← eq] at small
  omega

private def oldLeft (j : Fin 7) := ([0,2,3,4,5,6,7] : List (Fin 8)).get! j.val
private def oldRight (j : Fin 7) := ([10,12,15,14,11,9,13] : List (Fin 32)).get! j.val

theorem initial_rank : rank (board R parent sign start)=7 := by
  have body : TerminalPair.Legal D R start := by unfold TerminalPair.Legal; decide
  have upper := one_mobile start body 0 (fun _ _ => rfl)
  have data : (∀ i j, oldLeft i=oldLeft j → i=j) ∧ (∀ i j, oldRight i=oldRight j → i=j) ∧
      ∀ j, (∀ i, start i≠oldRight j) ∧
        (if sign (oldLeft j) then R (start (parent (oldLeft j))) (oldRight j)
          else R (oldRight j) (start (parent (oldLeft j)))) := by decide
  have lower := (matches_iff (board R parent sign start) 7).mp
    ⟨⟨oldLeft,data.1⟩,⟨oldRight,data.2.1⟩,fun j => (mem_candidates _ _ _ _ _).mpr
      ⟨(mem_free _ _).mpr (data.2.2 j).1,(data.2.2 j).2⟩⟩
  omega

/-- Relate the certificate directly to full embeddings of the original 17 labels. -/
theorem full_gives_eight (h : Fin 17 ↪ Fin 32) (pres : ∀ i j, Forced17.Tree i j → R (h i) (h j)) :
    8≤rank (board R parent sign (restrictCore h)) := by
  let leaf (l : Fin 8) : Fin 17 := ⟨9+l.val,by omega⟩
  have label : ∀ l : Fin 8, if sign l then Forced17.Tree (coreLabel (parent l)) (leaf l)
        else Forced17.Tree (leaf l) (coreLabel (parent l)) := by decide
  let right : Fin 8 ↪ Fin 32 := ⟨fun l => h (leaf l),fun _ _ e =>
    Fin.ext (by have eq := congrArg Fin.val (h.injective e); dsimp [leaf] at eq; omega)⟩
  apply (matches_iff _ _).mp
  refine ⟨Function.Embedding.refl _,right,fun l => (mem_candidates _ _ _ _ _).mpr ⟨?_,?_⟩⟩
  · apply (mem_free _ _).mpr
    intro i e
    have bad := congrArg Fin.val (h.injective (show h (coreLabel i)=h (leaf l) from e))
    dsimp [leaf,coreLabel] at bad
    omega
  · have arc := label l
    cases s : sign l <;> simp [s] at arc <;> simp [orient,s,right,restrictCore,pres _ _ arc]

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite

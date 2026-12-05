import Sumner_ForkSites
import Sumner_LabelledStars

namespace SumnerLocal.ThreeArmBounds.Pivot.ThreeFork
open Finset MixedBrooms SinkExtension LeafTransfer Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open PendantPivot

/-- The centre is 0, and labels 1 and 2 are its tips. -/
def Tips (s : Bool) (i j : Fin 3) : Prop :=
  if s then i=0 ∧ j≠0 else j=0 ∧ i≠0

/-- Attach the centre of the signed fork to p by the incoming edge 0 → p. -/
def Attach {X : Type} (D : X → X → Prop) (p : X) (s : Bool) : X ⊕ Fin 3 → X ⊕ Fin 3 → Prop
  | .inl u, .inl v => D u v
  | .inr i, .inl u => i=0 ∧ u=p
  | .inl _, .inr _ => False
  | .inr i, .inr j => Tips s i j

abbrev Proto {W : Type} [DecidableEq W] (F : W → W → Prop) (x : W) (t : ℕ) (s : Bool) :=
  Attach (Forward F {x} t) (.inl none) s

instance (s : Bool) : DecidableRel (Tips s) := by intro i j; unfold Tips; infer_instance
instance {X : Type} [DecidableEq X] (D : X → X → Prop) [DecidableRel D] (p : X) (s : Bool) :
    DecidableRel (Attach D p s) := by rintro (u|u) (v|v) <;> unfold Attach <;> infer_instance

/-- Four available positions contain a fork of either sign. -/
theorem inside {V : Type} [Fintype V] (R : V → V → Prop) (law : Tournament R)
    (S : Finset V) (s : Bool) (size : 4≤S.card) :
    ∃ g : Fin 3 ↪ V,(∀ i,g i∈S) ∧ ∀ i j,Tips s i j → R (g i) (g j) := by
  classical
  obtain ⟨A,hA,cA⟩ := le_card_iff_exists_subset_card.mp size
  let e := labels A cA
  obtain ⟨f,h1,h2⟩ := ForkExchange.four (fun i j => orient R s (e i) (e j))
    (tournament_pull (orient_law law s) e.injective)
  let g := ((Fin.castLEEmb (show 3≤4 by decide)).trans f).trans e
  have a : orient R s (g 0) (g 1) := h1
  have b : orient R s (g 0) (g 2) := h2
  have which (i : Fin 3) : i≠0 → i=1 ∨ i=2 := by
    have h : ∀ i : Fin 3,i≠0 → i=1 ∨ i=2 := by decide
    exact h i
  refine ⟨g,fun i => hA (labels_mem A cA _),?_⟩
  intro i j h
  cases s <;> simp [Tips] at h
  · obtain ⟨rfl,hi⟩ := h
    rcases which _ hi with rfl|rfl <;> assumption
  · obtain ⟨rfl,hj⟩ := h
    rcases which _ hj with rfl|rfl <;> assumption

/-- A three-edge star with the pivot as a designated leaf embeds on six vertices. -/
theorem little {V : Type} [Fintype V] (R : V → V → Prop) (law : Tournament R)
    (S : Finset V) (s : Bool) (size : 6≤S.card) :
    ∃ v∈S,∃ g : Fin 3 ↪ V,(∀ i,g i∈S ∧ g i≠v) ∧ R (g 0) v ∧
      ∀ i j,Tips s i j → R (g i) (g j) := by
  classical
  have build (c v u w : V) (hc : c∈S) (hv : v∈S) (hu : u∈S) (hw : w∈S)
      (cv : R c v) (cu : orient R s c u) (cw : orient R s c w)
      (uv : u≠v) (wv : w≠v) (uw : u≠w) :
      ∃ v∈S,∃ g : Fin 3 ↪ V,(∀ i,g i∈S ∧ g i≠v) ∧ R (g 0) v ∧
        ∀ i j,Tips s i j → R (g i) (g j) := by
    let g : Fin 3 ↪ V := ⟨[c,u,w].get,List.nodup_iff_injective_get.mp (by
      simp [List.nodup_cons,((orient_law law s _ _).mp cu).1,((orient_law law s _ _).mp cw).1,uw])⟩
    have cases3 : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
    refine ⟨v,hv,g,?_,cv,?_⟩
    · intro i; rcases cases3 i with rfl|rfl|rfl
      exacts [⟨hc,((law _ _).mp cv).1⟩,⟨hu,uv⟩,⟨hw,wv⟩]
    · intro i j h
      rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
        cases s <;> first | exact cu | exact cw | exact False.elim (by revert h; decide)
  cases s
  · obtain ⟨c,hc,hi,ho⟩ := Attachment.degrees_on R law S 2 1 (by omega)
    obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp hi
    obtain ⟨v,hv⟩ := card_pos.mp ho
    obtain ⟨su,uc⟩ := mem_filter.mp hu
    obtain ⟨sw,wc⟩ := mem_filter.mp hw
    obtain ⟨sv,cv⟩ := mem_filter.mp hv
    exact build c v u w hc sv su sw cv uc wc
      (fun h => ((law _ _).mp cv).2 (h ▸ uc)) (fun h => ((law _ _).mp cv).2 (h ▸ wc)) uw
  · obtain ⟨c,hc,_,ho⟩ := Attachment.degrees_on R law S 0 3 (by omega)
    obtain ⟨A,sub,ca⟩ := le_card_iff_exists_subset_card.mp ho
    let a := labels A ca
    have atA (i : Fin 3) : a i∈S ∧ R c (a i) := mem_filter.mp (sub (labels_mem A ca i))
    exact build c (a 0) (a 1) (a 2) hc (atA 0).1 (atA 1).1 (atA 2).1
      (atA 0).2 (atA 1).2 (atA 2).2
      (fun h => (by decide : (1:Fin 3)≠0) (a.injective h))
      (fun h => (by decide : (2:Fin 3)≠0) (a.injective h))
      (fun h => (by decide : (1:Fin 3)≠2) (a.injective h))

end SumnerLocal.ThreeArmBounds.Pivot.ThreeFork

import Sumner_AdjacentHall
import Sumner_FourWings

namespace SumnerLocal.ThreeArmBounds.TwoParents
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped BigOperators Classical

abbrev Nodes (C : Type) (r s : ℕ) := C ⊕ (Fin r ⊕ Fin s)
/-- Two homogeneous sets of private leaves on an arbitrary labelled core. -/
def Arc {C : Type} {r s : ℕ} (D : C → C → Prop) (p q : C) (b e : Bool) :
    Nodes C r s → Nodes C r s → Prop
  | .inl u, .inl v => D u v
  | .inl u, .inr (.inl _) => u=p ∧ b=true
  | .inl u, .inr (.inr _) => u=q ∧ e=true
  | .inr (.inl _), .inl v => v=p ∧ b=false
  | .inr (.inr _), .inl v => v=q ∧ e=false
  | .inr _, .inr _ => False

instance {C : Type} [DecidableEq C] {r s : ℕ} (D : C → C → Prop) [DecidableRel D]
    (p q : C) (b e : Bool) : DecidableRel (@Arc C r s D p q b e) := by
  rintro (c|i|j) (d|k|m) <;> unfold Arc <;> infer_instance

/-- Exact two-set Hall allocation. The third inequality handles shared vertices. -/
theorem allocate {V : Type} [DecidableEq V] (A B : Finset V) (r s : ℕ)
    (ha : r≤A.card) (hb : s≤B.card) (hu : r+s≤(A∪B).card) :
    ∃ f : Fin r ↪ V, ∃ g : Fin s ↪ V, (∀ i,f i∈A) ∧ (∀ j,g j∈B) ∧ ∀ i j,f i≠g j := by
  classical
  let count : Bool → ℕ := fun t => if t then s else r
  let pool : Bool → Finset V := fun t => if t then B else A
  have hall (U : Finset Bool) : (∑ i ∈ U, count i)≤(U.biUnion pool).card := by
    have casesU : ∀ U : Finset Bool, U=∅ ∨ U={false} ∨ U={true} ∨ U={false,true} := by decide
    rcases casesU U with h|h|h|h <;> subst U <;> simp_all [count,pool]
  obtain ⟨slot,mem⟩ := Adjacent.allocate count pool hall
  let f : Fin r ↪ V := ⟨fun i => slot ⟨false,i⟩,fun _ _ h => sigma_mk_injective (β:=fun i => Fin (count i)) (slot.injective h)⟩
  let g : Fin s ↪ V := ⟨fun i => slot ⟨true,i⟩,fun _ _ h => sigma_mk_injective (β:=fun i => Fin (count i)) (slot.injective h)⟩
  exact ⟨f,g,fun i => mem ⟨false,i⟩, fun j => mem ⟨true,j⟩,
    fun _ _ h => Bool.false_ne_true (congrArg Sigma.fst (slot.injective h))⟩

noncomputable def freePool {C V : Type} [Fintype C] [Fintype V] (R : V → V → Prop)
    (f : C ↪ V) (p : C) (b : Bool) := nb (orient R b) (f p) \ univ.map f

/-- Extend an already embedded core while preserving all its images, including
both parents, in any two directions and at any distance. -/
theorem extend {C V : Type} [Fintype C] [Fintype V] {D : C → C → Prop}
    (R : V → V → Prop) (f : C ↪ V) (core : ∀ i j,D i j → R (f i) (f j))
    (p q : C) (b e : Bool) (r s : ℕ)
    (ha : r≤(freePool R f p b).card) (hb : s≤(freePool R f q e).card)
    (hu : r+s≤(freePool R f p b∪freePool R f q e).card) :
    ∃ g : Nodes C r s ↪ V, (∀ c,g (.inl c)=f c) ∧ ∀ i j, Arc D p q b e i j → R (g i) (g j) := by
  classical
  obtain ⟨l,h,la,hb',apart⟩ := allocate _ _ r s ha hb hu
  have leafL (i) := mem_sdiff.mp (la i)
  have leafR (i) := mem_sdiff.mp (hb' i)
  have hit (c) : f c∈univ.map f := mem_map.mpr ⟨c,mem_univ _,rfl⟩
  let g := combine f (combine l h apart) (by
    rintro c (i|j) eq
    · exact (leafL i).2 (eq ▸ hit c)
    · exact (leafR j).2 (eq ▸ hit c))
  refine ⟨g,fun _ => rfl,?_⟩
  rintro (c|i|j) (d|k|m) arc
  · exact core _ _ arc
  · obtain ⟨rfl,rfl⟩ := arc; exact (mem_nb _ _ _).mp (leafL k).1
  · obtain ⟨rfl,rfl⟩ := arc; exact (mem_nb _ _ _).mp (leafR m).1
  · obtain ⟨rfl,rfl⟩ := arc; exact (mem_nb (orient R false) _ _).mp (leafL i).1
  · exact arc.elim
  · exact arc.elim
  · obtain ⟨rfl,rfl⟩ := arc; exact (mem_nb (orient R false) _ _).mp (leafR j).1
  · exact arc.elim
  · exact arc.elim

/-- Predetermine both parent images: at most |C|-2 further core vertices can
consume their external neighbourhoods or the union. -/
theorem reserve {C V : Type} [Fintype C] [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (f : C ↪ V) (p q : C) (ne : p≠q) (b e : Bool) (r s : ℕ)
    (A B : Finset V) (locationsA : ∀ v∈A, v≠f q ∧ orient R b (f p) v)
    (locationsB : ∀ v∈B, v≠f p ∧ orient R e (f q) v)
    (ha : r+(Fintype.card C-2)≤A.card) (hb : s+(Fintype.card C-2)≤B.card)
    (hu : r+s+(Fintype.card C-2)≤(A∪B).card) :
    r≤(freePool R f p b).card ∧ s≤(freePool R f q e).card ∧
    r+s≤(freePool R f p b∪freePool R f q e).card := by
  classical
  let used := ((univ.erase p).erase q).map f
  have size : used.card=Fintype.card C-2 := by
    simp only [used,card_map,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ q⟩),
      card_erase_of_mem (mem_univ p),card_univ]; omega
  have free {v : V} (vp : v≠f p) (vq : v≠f q) (hv : v∉used) : v∉univ.map f := by
    rintro h
    obtain ⟨c,_,rfl⟩ := mem_map.mp h
    exact hv (mem_map.mpr ⟨c,mem_erase.mpr ⟨fun eq => vq (congrArg f eq),
      mem_erase.mpr ⟨fun eq => vp (congrArg f eq),mem_univ _⟩⟩,rfl⟩)
  have subA : A\used⊆freePool R f p b := by
    intro v h; obtain ⟨loc,off⟩ := mem_sdiff.mp h; obtain ⟨vq,edge⟩ := locationsA v loc
    exact mem_sdiff.mpr ⟨(mem_nb _ _ _).mpr edge,
      free (((orient_law ht b _ _).mp edge).1.symm) vq off⟩
  have subB : B\used⊆freePool R f q e := by
    intro v h; obtain ⟨loc,off⟩ := mem_sdiff.mp h; obtain ⟨vp,edge⟩ := locationsB v loc
    exact mem_sdiff.mpr ⟨(mem_nb _ _ _).mpr edge,
      free vp (((orient_law ht e _ _).mp edge).1.symm) off⟩
  have subU : (A∪B)\used⊆freePool R f p b∪freePool R f q e := by
    intro v h; obtain ⟨loc,off⟩ := mem_sdiff.mp h
    rcases mem_union.mp loc with va|vb
    · exact mem_union_left _ (subA (mem_sdiff.mpr ⟨va,off⟩))
    · exact mem_union_right _ (subB (mem_sdiff.mpr ⟨vb,off⟩))
  have one := (le_card_sdiff used A).trans (card_le_card subA)
  have two := (le_card_sdiff used B).trans (card_le_card subB)
  have both := (le_card_sdiff used (A∪B)).trans (card_le_card subU)
  omega

end SumnerLocal.ThreeArmBounds.TwoParents

import Sumner_SevenSiteMoves

namespace SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite
open Finset Forced17 MixedBrooms.Attachment.Graft
open DirectionExamples (D)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

noncomputable def five : Finset (Fin 32) := {0,1,9,10,11}
private def room (v : Fin 32) := ∀ i : Fin 9, i≠0 → i≠1 → start i≠v
private instance (v) : Decidable (room v) := by unfold room; infer_instance
private def allows (z : Fin 32) (l : Fin 8) (v : Fin 32) :=
  (room v ∧ z≠v) ∧
    (if sign l then R (if parent l=0 then z else start (parent l)) v
     else R v (if parent l=0 then z else start (parent l)))
private instance (z l v) : Decidable (allows z l v) := by unfold allows; infer_instance
private noncomputable def raw (z : Fin 32) (l : Fin 8) := univ.filter (allows z l)
noncomputable def provisional (z : Fin 32) := (TerminalPair.gap start 0 1 z).options R parent sign

private theorem in_room : ∀ z∈five, room z := by decide
private theorem actual {z} (h : z∈five) : provisional z = raw z := by
  classical
  funext l
  ext v
  have t := TerminalPair.provisional_row R parent sign start (by decide : (0:Fin 9)≠1)
    (by decide) (in_room z h) l v
  by_cases e : parent l=0 <;> simpa [provisional,raw,allows,orient,TerminalPair.Room,room,e] using t

private def choice (z : Fin 32) (j : Fin 8) : Fin 32 :=
  ((if z=0 then [10,9,12,15,14,11,1,13]
    else if z=1 then [9,0,12,15,14,11,10,13]
    else if z=9 then [11,10,12,15,14,1,0,13]
    else if z=10 then [11,1,12,15,14,9,0,13]
    else [1,0,12,15,14,10,9,13]) : List (Fin 32)).get! j.val

theorem provisional_eight {z : Fin 32} (hz : z∈five) : rank (provisional z)=8 := by
  rw [actual hz]
  obtain ⟨idx,_,_⟩ := realizes (raw z)
  have cap : rank (raw z)≤8 := by simpa using Fintype.card_le_of_embedding idx
  have data := (by decide : ∀ z∈five, (∀ i j, choice z i=choice z j → i=j) ∧
    ∀ j, allows z j (choice z j)) z hz
  exact Nat.le_antisymm cap ((matches_iff (raw z) 8).mp
    ⟨Function.Embedding.refl _,⟨choice z,data.1⟩,fun j => mem_filter.mpr ⟨mem_univ _,data.2 j⟩⟩)

private theorem normalize_union (d d' : DecidableEq (Fin 32)) (J : Finset (Fin 8)) (t : Fin 8 → Finset (Fin 32)) :
    @Finset.biUnion _ _ d J t = @Finset.biUnion _ _ d' J t := by
  ext v
  simp only [mem_biUnion]

/-- The same four leaf labels account for every critical column at all five parent sites. -/
theorem exact_columns {z : Fin 32} (hz : z∈five) :
    CriticalColumns.largest (provisional z)=four ∧
    CriticalColumns.forced (provisional z)=five.erase z := by
  classical
  have rank8 := provisional_eight hz
  rw [actual hz] at rank8 ⊢
  have info := (by decide : ∀ z∈five, four.biUnion (raw z)=five.erase z ∧
      ∀ l, l∉four → 9≤(raw z l).card) z hz
  have tight : CriticalColumns.Tight (raw z) four := by
    unfold CriticalColumns.Tight
    have toErase (d : DecidableEq (Fin 32)) : @Finset.biUnion _ _ d four (raw z)=@Finset.erase (Fin 32) (instDecidableEqFin 32) five z :=
      (normalize_union d _ _ _).trans info.1
    have size := (by decide : ∀ x∈five, (five.erase x).card=4) z hz
    rw [toErase,size,rank8]
    decide
  let J := CriticalColumns.largest (raw z)
  have norm : CriticalColumns.forced (raw z)=J.biUnion (raw z) := normalize_union _ _ _ _
  have spec := CriticalColumns.largest_spec (raw z)
  have eq : J=four := by
    apply Subset.antisymm _ (spec.2 four tight)
    intro l hl
    by_contra no
    have w := info.2 l no
    have sub : raw z l⊆J.biUnion (raw z) := fun v hv => mem_biUnion.mpr ⟨l,hl,hv⟩
    have x := card_le_card sub
    have k := CriticalColumns.forced_card (raw z)
    rw [norm] at k
    omega
  refine ⟨eq,?_⟩
  rw [norm,eq]
  exact (normalize_union _ _ _ _).trans info.1

theorem pair_exits {z : Fin 32} (hz : z∈five) :
    TerminalPair.exits D R start 0 1 z = five.filter (fun y => R y z) := by
  classical
  ext y
  rw [TerminalPair.exit_iff D R start (by decide : (0:Fin 9)≠1) (in_room z hz),mem_filter]
  have ready : ∀ y, TerminalPair.Ready D R start 0 1 y ↔ y∈five := by
    unfold TerminalPair.Ready TerminalPair.Room
    decide
  rw [ready]
  constructor
  · rintro ⟨good,_,edge,_⟩; exact ⟨good,edge (by decide)⟩
  · rintro ⟨good,edge⟩
    exact ⟨good,Ne.symm ((host_profile.1 y z).mp edge).1,fun _ => edge,fun h => False.elim ((by decide : ¬D 0 1) h)⟩

theorem rank_after_neighbor {z : Fin 32} (hz : z∈five) :
    (TerminalPair.exits D R start 0 1 z).card=2 ∧
    ∀ y∈TerminalPair.exits D R start 0 1 z, rank (drop (provisional z) y)=7 := by
  classical
  rw [pair_exits hz]
  refine ⟨(by decide : ∀ z∈five, (five.filter (fun y => R y z)).card=2) z hz,?_⟩
  intro y hy
  obtain ⟨inside,edge⟩ := mem_filter.mp hy
  have loss := (CriticalColumns.loss_iff (provisional z) y).mpr
    ((exact_columns hz).2.symm ▸ mem_erase.mpr ⟨((host_profile.1 y z).mp edge).1,inside⟩)
  have bounds := (delete_bounds (provisional z) y).1
  rw [provisional_eight hz] at loss bounds
  omega

noncomputable def movedCore (h : Fin 17 ↪ Fin 32) : Finset (Fin 9) :=
  univ.filter (fun i => h (coreLabel i)≠start i)

/-- Any complete copy moves a central label and changes at least two core images. -/
theorem necessary_moves (h : Fin 17 ↪ Fin 32) (pres : ∀ i j, Forced17.Tree i j → R (h i) (h j)) :
    (∃ i∈center, h (coreLabel i)≠start i) ∧ 2≤(movedCore h).card := by
  classical
  let g := restrictCore h
  have leg : TerminalPair.Legal D R g := fun i j edge => pres _ _ edge
  have high := full_gives_eight h pres
  have inside : ∃ i∈center, h (coreLabel i)≠start i := by
    by_contra! keep
    exact (by decide : ¬8≤7) (high.trans (four_mobile g leg keep))
  refine ⟨inside,?_⟩
  obtain ⟨i,_,moved⟩ := inside
  have mem (j : Fin 9) : j∈movedCore h ↔ h (coreLabel j)≠start j := by simp [movedCore]
  by_contra! small
  have atMostOne : (movedCore h).card≤1 := by omega
  have rest (j : Fin 9) (diff : j≠i) : g j=start j := by
    by_contra other
    exact diff (card_le_one.mp atMostOne _ ((mem j).mpr other) _ ((mem i).mpr moved))
  exact (by decide : ¬8≤7) (high.trans (one_mobile g leg i rest))

theorem minimum_attained : ∃ h : Fin 17 ↪ Fin 32, (∀ i j, Forced17.Tree i j → R (h i) (h j)) ∧
    movedCore h=({1,2} : Finset (Fin 9)) ∧ (movedCore h).card=2 := by
  classical
  let h : Fin 17 ↪ Fin 32 := ⟨copy,full_copy.1⟩
  have eq : movedCore h=({1,2} : Finset (Fin 9)) := by
    ext i
    simp only [movedCore,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    change (¬copy (coreLabel i)=start i) ↔ _
    rw [full_copy.2.2.1 i]
    tauto
  exact ⟨h,full_copy.2.1,eq,eq ▸ (by decide : ({1,2} : Finset (Fin 9)).card=2)⟩

end SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SevenSite

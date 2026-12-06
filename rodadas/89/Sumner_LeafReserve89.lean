import Sumner_PinnedExample87

namespace SumnerLocal.ThreeArmBounds.Pivot.Round89
open Finset MixedBrooms SinkExtension Attachment.Graft Round86 Round85.LastLeaf Round87
open scoped Classical
variable {V : Type} [Fintype V]

/-- Two prunings with opposite deleted-leaf orientations, each avoiding one
common site, cannot both fail there if their parent images agree. -/
theorem switch_sign {X Y : Type} [Fintype X] [Fintype Y]
    {D : X → X → Prop} {E : Y → Y → Prop} {R : V → V → Prop}
    (tour : Tournament R) {p : X} {q : Y} {f : X ↪ V} {g : Y ↪ V}
    (hf : Rooted D R p (f p) f) (hg : Rooted E R q (g q) g)
    (same : f p = g q) {z : V} (fz : z ∈ LeafHall.free f) (gz : z ∈ LeafHall.free g) :
    Embeds (LeafTransfer.Add D p true 1) R ∨ Embeds (LeafTransfer.Add E q false 1) R := by
  by_cases hit : R (f p) z
  · obtain ⟨e,_,_,ok⟩ := extend_at (b:=true) hf fz hit
    exact Or.inl ⟨e,ok⟩
  · have back : R z (g q) := same ▸ (tour z (f p)).mpr ⟨((LeafHall.mem_free f z).mp fz p).symm,hit⟩
    obtain ⟨e,_,_,ok⟩ := extend_at (b:=false) hg gz back
    exact Or.inr ⟨e,ok⟩

/-- At Sumner order the two opposite-sign eligible sets cannot share even
one site. D and E may be different prunings of the same target. -/
theorem opposite_disjoint {X Y : Type} [Fintype X] [Fintype Y]
    {D : X → X → Prop} {E : Y → Y → Prop} {R : V → V → Prop}
    (tour : Tournament R) (p : X) (q : Y) (k : ℕ)
    (size : Fintype.card V = 2*k) (l₁ l₂ : ℕ) (h₁ : k ≤ l₁) (h₂ : k ≤ l₂) :
    Disjoint (eligible D R p true l₁) (eligible E R q false l₂) := by
  apply disjoint_left.mpr
  intro v hp hm
  have hi := (mem_filter.mp hp).2
  have ho := (mem_filter.mp hm).2
  let I := opposite R true v
  let O := opposite R false v
  have dis : Disjoint I O := disjoint_left.mpr (fun z hz hw =>
    ((tour z v).mp (mem_filter.mp hz).2).2 (mem_filter.mp hw).2)
  have sub : I ∪ O ⊆ univ.erase v := by
    intro z hz
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rcases mem_union.mp hz with h|h
    · exact ((tour z v).mp (mem_filter.mp h).2).1
    · exact ((tour v z).mp (mem_filter.mp h).2).1.symm
  have le := card_le_card sub
  rw [card_union_of_disjoint dis, card_erase_of_mem (mem_univ v),card_univ,size] at le
  change l₁ ≤ I.card at hi
  change l₂ ≤ O.card at ho
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  omega

/-- Exact obstructions to the seven choices of a six-site reserve for three
same-sign leaves. All directions use the oriented host relation T. -/
theorem erase_reserve_iff {T : V → V → Prop} (tour : Tournament T)
    {P : Finset V} (seven : P.card=7)
    (cover : CoversPairs T P) {t : V} (ht : t ∈ P) :
    (∀ x ∉ P.erase t, 3 ≤ ((P.erase t).filter (T x)).card) ↔
      ¬∃ x ∉ P, (P.filter (T x)).card=3 ∧ T x t := by
  have count (x : V) : (P.erase t).filter (T x) = (P.filter (T x)).erase t := by
    ext z; simp [and_left_comm,and_assoc,and_comm]
  constructor
  · rintro ok ⟨x,hx,size,edge⟩
    have lo := ok x (fun h => hx (mem_erase.mp h).2)
    rw [count,card_erase_of_mem (mem_filter.mpr ⟨ht,edge⟩),size] at lo
    omega
  · intro no x outside
    have lo : 3 ≤ (P.filter (T x)).card := three_successors tour (by have := P.card_le_univ; omega) cover x
    rw [count]
    by_cases mem : t ∈ P.filter (T x)
    · rw [card_erase_of_mem mem]
      have edge := (mem_filter.mp mem).2
      have xt : x ≠ t := ((tour _ _).mp edge).1
      have xp : x ∉ P := fun h => outside (mem_erase.mpr ⟨xt,h⟩)
      have neq : (P.filter (T x)).card ≠ 3 := fun eq => no ⟨x,xp,eq,edge⟩
      omega
    · rwa [erase_eq_of_not_mem mem]

/-- If every candidate fails, at least three distinct exterior sites witness
the failures. Each sends exactly three arcs to P, hence receives four. -/
theorem three_external {T : V → V → Prop}
    (tour : Tournament T) {P : Finset V}
    (seven : P.card=7) (cover : CoversPairs T P)
    (fail : ∀ t ∈ P, ¬∀ x ∉ P.erase t, 3 ≤ ((P.erase t).filter (T x)).card) :
    3 ≤ ((univ \ P).filter (fun x => (P.filter (T x)).card=3)).card := by
  let B := (univ \ P).filter (fun x => (P.filter (T x)).card=3)
  have sub : P ⊆ B.biUnion (fun x => P.filter (T x)) := by
    intro t ht
    have ex := not_not.mp (fun no => fail t ht ((erase_reserve_iff tour seven cover ht).mpr no))
    obtain ⟨x,hx,size,edge⟩ := ex
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,size⟩,mem_filter.mpr ⟨ht,edge⟩⟩
  have bound := (card_le_card sub).trans (card_biUnion_le)
  have sizes : (∑ x ∈ B, (P.filter (T x)).card) = B.card * 3 := by
    calc
      _ = ∑ _x ∈ B, 3 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = _ := by simp
  rw [sizes,seven] at bound
  change 3 ≤ B.card
  omega

/-- A failed six-site search costs at least twelve outgoing cut arcs of P. -/
theorem twelve_cut_arcs {T : V → V → Prop} (tour : Tournament T)
    {P : Finset V} (seven : P.card=7) (cover : CoversPairs T P)
    (fail : ∀ t ∈ P, ¬∀ x ∉ P.erase t, 3 ≤ ((P.erase t).filter (T x)).card) :
    12 ≤ ∑ x ∈ univ \ P, (P.filter (fun y => T y x)).card := by
  let B := (univ \ P).filter (fun x => (P.filter (T x)).card=3)
  have lo : 3 ≤ B.card := three_external tour seven cover fail
  have four (x : V) (hx : x ∈ B) : (P.filter (fun y => T y x)).card = 4 := by
    obtain ⟨outside,three⟩ := mem_filter.mp hx
    have part : P.filter (fun y => T y x) = P \ P.filter (T x) := by
      ext y
      simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨hy,edge⟩
        exact ⟨hy,fun pair => ((tour _ _).mp edge).2 pair.2⟩
      · rintro ⟨hy,neg⟩
        exact ⟨hy,(tour _ _).mpr ⟨fun eq => (mem_sdiff.mp outside).2 (eq ▸ hy),fun edge => neg ⟨hy,edge⟩⟩⟩
    rw [part,card_sdiff (filter_subset _ _),seven,three]
  calc
    12 ≤ B.card * 4 := by omega
    _ = ∑ x ∈ B, (P.filter (fun y => T y x)).card := by
      symm
      calc
        _ = ∑ _x ∈ B, 4 := sum_congr rfl four
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)

/-- The original R86 host admits all seven of these three-leaf reserves. -/
theorem host_reserves : ∀ t : Fin 32, Round86.SevenParents.high t →
    ∀ x : Fin 32, ¬(Round86.SevenParents.high x ∧ x ≠ t) →
    3 ≤ ((univ : Finset (Fin 32)).filter (fun y =>
      Round86.SevenParents.high y ∧ y ≠ t ∧ Round86.SevenParents.R x y)).card := by
  decide

set_option linter.hashCommand false
#print axioms switch_sign
#print axioms opposite_disjoint
#print axioms erase_reserve_iff
#print axioms three_external
#print axioms twelve_cut_arcs
#print axioms host_reserves
end SumnerLocal.ThreeArmBounds.Pivot.Round89

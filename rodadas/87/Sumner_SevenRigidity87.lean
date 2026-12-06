import Sumner_ReservedPair86

namespace SumnerLocal.ThreeArmBounds.Pivot.Round87
open Finset MixedBrooms SinkExtension Attachment.Graft Round86
open scoped BigOperators Classical
variable {V : Type} [Fintype V]

noncomputable def successors (T : V → V → Prop) (P : Finset V) (v : V) := P.filter (T v)
noncomputable def predecessors (T : V → V → Prop) (P : Finset V) (v : V) := P.filter (fun i => T i v)

theorem mem_succ {T : V → V → Prop} {P : Finset V} {v x : V} :
    x∈successors T P v ↔ x∈P ∧ T v x := mem_filter
theorem mem_pred {T : V → V → Prop} {P : Finset V} {v x : V} :
    x∈predecessors T P v ↔ x∈P ∧ T x v := mem_filter

/-- Local score sum, in the normalization of R21's internal-edge count. -/
private theorem score_sum {T : V → V → Prop} (tour : Tournament T) (P : Finset V) :
    2*(∑ i ∈ P, (successors T P i).card)=P.card*(P.card-1) := by
  classical
  let w (i j : V) := if T i j then 1 else 0
  have pair (i j : V) : w i j + w j i = if j≠i then 1 else 0 := by
    by_cases eq : j=i
    · subst j; simp [w,show ¬T i i from fun h => ((tour _ _).mp h).1 rfl]
    · by_cases h : T i j
      · simp [w,h,((tour _ _).mp h).2,eq]
      · simp [w,h,(tour j i).mpr ⟨eq,h⟩,eq]
  have count : 2*(∑ i ∈ P, ∑ j ∈ P, w i j)=P.card*(P.card-1) := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]; simp_rw [← sum_add_distrib,pair,sum_boole]
    calc
      _ = ∑ _i ∈ P, (P.card-1) := by
        apply sum_congr rfl; intro i hi; rw [filter_ne',card_erase_of_mem hi]; simp
      _ = _ := by simp
  simpa [successors,w,sum_boole] using count

private theorem regular {T : V → V → Prop} (tour : Tournament T) {S : Finset V} {k : ℕ}
    (size : S.card=2*k+1) (lo : ∀ i∈S, k≤(successors T S i).card) :
    ∀ i∈S, (successors T S i).card=k := by
  classical
  have h := score_sum tour S
  rw [size, Nat.add_sub_cancel] at h
  have eq : (∑ _i ∈ S,k)=(∑ i ∈ S,(successors T S i).card) := by
    rw [sum_const,Nat.nsmul_eq_mul,size]; nlinarith
  intro i hi
  exact ((sum_eq_sum_iff_of_le lo).mp eq i hi).symm

/-- A nonempty tournament in which every vertex has k internal successors
has order at least 2k+1. -/
theorem score_floor {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (live : P.Nonempty) (k : ℕ) (lo : ∀ i∈P, k≤(successors T P i).card) :
    2*k+1≤P.card := by
  classical
  have total := score_sum tour P
  have bound := sum_le_sum lo
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  have mult : P.card*(2*k)≤P.card*(P.card-1) := by
    rw [← total]
    calc
      _ = 2*(P.card*k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 bound
  have pos := card_pos.mpr live
  have h := Nat.le_of_mul_le_mul_left mult pos
  omega

theorem seven_scores {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (size : P.card=7) (cover : CoversPairs T P) {v : V} (hv : v∈P) :
    (successors T P v).card=3 ∧ (predecessors T P v).card=3 := by
  classical
  have all := P.card_le_univ
  have many : 1<Fintype.card V := by omega
  have out := regular (k:=3) tour size (fun x _ => three_successors tour many cover x) v hv
  refine ⟨out,?_⟩
  have dis : Disjoint (successors T P v) (predecessors T P v) := by
    apply disjoint_left.mpr; intro x hx hy
    exact ((tour _ _).mp (mem_succ.mp hx).2).2 (mem_pred.mp hy).2
  have eq : successors T P v∪predecessors T P v=P.erase v := by
    ext x
    rw [mem_union,mem_succ,mem_pred,mem_erase]
    constructor
    · rintro (⟨h,a⟩|⟨h,a⟩)
      · exact ⟨((tour _ _).mp a).1.symm,h⟩
      · exact ⟨((tour _ _).mp a).1,h⟩
    · rintro ⟨ne,h⟩; by_cases a : T v x
      · exact Or.inl ⟨h,a⟩
      · exact Or.inr ⟨h,(tour _ _).mpr ⟨ne,a⟩⟩
  have card := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_erase_of_mem hv,out,size] at card
  omega

/-- The three internal successors of a form a directed triangle. -/
theorem triangle_scores {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (size : P.card=7) (cover : CoversPairs T P) {a c : V} (ha : a∈P)
    (hc : c∈successors T P a) : (successors T (successors T P a) c).card=1 := by
  apply regular (k:=1) tour (seven_scores tour size cover ha).1 _ c hc
  intro u hu
  obtain ⟨x,hx,ax,ux⟩ := cover a u ((tour _ _).mp (mem_succ.mp hu).2).1
  exact card_pos.mpr ⟨x,mem_succ.mpr ⟨mem_succ.mpr ⟨hx,ax⟩,ux⟩⟩

/-- The successor is unique among the seven eligible sites. -/
theorem unique_common {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (size : P.card=7) (cover : CoversPairs T P) {a c : V} (ha : a∈P) (hc : c∈P) (ne : a≠c) :
    ∃! v, v∈P ∧ T a v ∧ T c v := by
  classical
  obtain ⟨v,hv,av,cv⟩ := cover a c ne
  refine ⟨v,⟨hv,av,cv⟩,?_⟩
  rintro w ⟨hw,aw,cw⟩
  have inOrder {i j : V} (hi : i∈P) (hj : j∈P) (arc : T i j)
      (iw : T i w) (jw : T j w) (iv : T i v) (jv : T j v) : w=v := by
    have one := triangle_scores tour size cover hi (mem_succ.mpr ⟨hj,arc⟩)
    exact card_le_one.mp one.le _ (mem_succ.mpr ⟨mem_succ.mpr ⟨hw,iw⟩,jw⟩)
      _ (mem_succ.mpr ⟨mem_succ.mpr ⟨hv,iv⟩,jv⟩)
  by_cases arc : T a c
  · exact inOrder ha hc arc aw cw av cv
  · exact inOrder hc ha ((tour _ _).mpr ⟨ne.symm,arc⟩) cw aw cv av

/-- For a specified attained site v, reserving two distinct predecessors pins
the parent there in EVERY legal pruned copy avoiding both, under nonextension. -/
theorem pin_parent {X : Type} [Fintype X] {D : X → X → Prop} {R : V → V → Prop}
    {p : X} {b : Bool} {P : Finset V} (tour : Tournament R) (size : P.card=7)
    (cover : CoversPairs (orient R b) P) (no : ¬Embeds (LeafTransfer.Add D p b 1) R)
    (all : ∀ (f : X ↪ V), Round85.LastLeaf.Rooted D R p (f p) f → f p∈P)
    {a c v : V} (hv : v∈P) (ha : a∈predecessors (orient R b) P v)
    (hc : c∈predecessors (orient R b) P v) (ne : a≠c)
    {f : X ↪ V} (root : Round85.LastLeaf.Rooted D R p (f p) f)
    (fa : a∈LeafHall.free f) (fc : c∈LeafHall.free f) : f p=v := by
  have h := unique_common (orient_law tour b) size cover (mem_pred.mp ha).1 (mem_pred.mp hc).1 ne
  have wrong := Round85.LastLeaf.free_subset_opposite tour no root
  exact h.unique ⟨all f root,(mem_filter.mp (wrong fa)).2,(mem_filter.mp (wrong fc)).2⟩
    ⟨hv,(mem_pred.mp ha).2,(mem_pred.mp hc).2⟩

end SumnerLocal.ThreeArmBounds.Pivot.Round87

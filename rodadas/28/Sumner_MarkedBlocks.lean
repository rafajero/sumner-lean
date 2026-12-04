import Sumner_RootBridge

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks
open Finset Graft
variable {V : Type} [Fintype V]

/-- Partition the host so that each part has room for an entire pattern and
contains enough of the originally prescribed marks. -/
theorem split_marks [DecidableEq V] (M : Finset V) {k n : ℕ} (fit : k ≤ n)
    (marks : 2*k ≤ M.card) (room : 2*n ≤ Fintype.card V) :
    ∃ D : Finset V, n ≤ D.card ∧ n ≤ Dᶜ.card ∧
      k ≤ (D ∩ M).card ∧ k ≤ (Dᶜ ∩ M).card := by
  obtain ⟨S,sm,sc⟩ := exists_smaller_set M k (by omega)
  have rem : k ≤ (M \ S).card := by rw [card_sdiff sm, sc]; omega
  obtain ⟨T,td,tc⟩ := exists_smaller_set (M \ S) k rem
  have st : S ⊆ Tᶜ := by
    intro v hv
    exact mem_compl.mpr (fun vt => (mem_sdiff.mp (td vt)).2 hv)
  have cap : n-k + S.card ≤ Tᶜ.card := by rw [card_compl,tc,sc]; omega
  obtain ⟨D,sd,dt,dc⟩ := exists_intermediate_set (n-k) cap st
  have dc' : D.card = n := by omega
  have left : S ⊆ D ∩ M := fun _ h => mem_inter.mpr ⟨sd h, sm h⟩
  have right : T ⊆ Dᶜ ∩ M := by
    intro v vt
    exact mem_inter.mpr ⟨mem_compl.mpr (fun vd => (mem_compl.mp (dt vd)) vt),
      (mem_sdiff.mp (td vt)).1⟩
  refine ⟨D,dc'.ge,?_,sc ▸ card_le_card left,tc ▸ card_le_card right⟩
  rw [card_compl,dc']; omega

/-- A single embedding with both bridge endpoints in the prescribed set. -/
def Both (R : V → V → Prop) (A B : Shape) (d : Bool) (M : Finset V) : Prop :=
  ∃ f : (A.Nodes ⊕ B.Nodes) ↪ V, (∀ i j, (joined A B d).arc i j → R (f i) (f j)) ∧
    f (.inl A.root) ∈ M ∧ f (.inr B.root) ∈ M

private theorem assemble {R : V → V → Prop} {A B : Shape} {d : Bool} {M D E : Finset V}
    (disj : Disjoint D E) {x : {v // v ∈ D}} {y : {v // v ∈ E}}
    (xm : x.val ∈ M) (ym : y.val ∈ M)
    (a : Copy A _ (fun i j => R i.val j.val) x)
    (b : Copy B _ (fun i j => R i.val j.val) y)
    (edge : orient R d x.val y.val) : Both R A B d M := by
  obtain ⟨a,ax,ar⟩ := a
  obtain ⟨b,by',br⟩ := b
  let av : {v // v ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let bv : {v // v ∈ E} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have sep (i j) : (a.trans av) i ≠ (b.trans bv) j := by
    intro eq
    change (a i).val = (b j).val at eq
    exact disjoint_left.mp disj (a i).property (eq ▸ (b j).property)
  let f := combine (a.trans av) (b.trans bv) sep
  have lx : f (.inl A.root) = x.val := congrArg Subtype.val ax
  have ry : f (.inr B.root) = y.val := congrArg Subtype.val by'
  refine ⟨f,?_,lx ▸ xm,ry ▸ ym⟩
  rintro i j (⟨u,v,rfl,rfl,uv⟩|⟨u,v,rfl,rfl,uv⟩|uv)
  · exact ar u v uv
  · exact br u v uv
  · cases d <;> obtain ⟨rfl,rfl⟩ := uv <;> simpa only [lx,ry] using edge

/-- In each of two disjoint blocks choose one marked vertex able to root
either pattern. The tournament edge between the choices assigns the roles. -/
theorem both_marked {A B : Shape} {m q NA NB k n : ℕ}
    (left : Guaranteed (Copy A) m NA) (right : Guaranteed (Copy B) q NB)
    (candidates : m+q ≤ k+1) (fit : k ≤ n) (ra : NA ≤ n) (rb : NB ≤ n)
    (R : V → V → Prop) (ht : Tournament R) (d : Bool) (M : Finset V)
    (marks : 2*k ≤ M.card) (room : 2*n ≤ Fintype.card V) : Both R A B d M := by
  classical
  obtain ⟨D,cd,ce,md,me⟩ := split_marks M fit marks room
  have pick (E : Finset V) (space : n ≤ E.card) (enough : k ≤ (E ∩ M).card) :
      ∃ z : {v // v ∈ E}, z.val ∈ M ∧
        Copy A _ (fun i j => R i.val j.val) z ∧ Copy B _ (fun i j => R i.val j.val) z := by
    obtain ⟨z,zm,az,bz⟩ := common_root left right _ (induced ht E) (restrictMarks E M)
      (by rw [card_restrict]; omega) (by rw [Fintype.card_coe]; omega)
      (by rw [Fintype.card_coe]; omega)
    exact ⟨z,(mem_filter.mp zm).2,az,bz⟩
  obtain ⟨x,xm,ax,bx⟩ := pick D cd md
  obtain ⟨y,ym,ay,by'⟩ := pick Dᶜ ce me
  have sep : Disjoint D Dᶜ := disjoint_compl_right
  have neq : y.val ≠ x.val := fun eq => (mem_compl.mp y.property) (eq ▸ x.property)
  by_cases edge : orient R d x.val y.val
  · exact assemble sep xm ym ax by' edge
  · exact assemble sep.symm ym xm ay bx ((orient_law ht d _ _).mpr ⟨neq,edge⟩)

/-- Same labelled tree and arcs as joined; the Boolean selects its right or left endpoint. -/
noncomputable def rootedAt (A B : Shape) (d rightRoot : Bool) : Shape :=
  { joined A B d with root := if rightRoot then Sum.inr B.root else Sum.inl A.root }

theorem fixed_endpoint {R : V → V → Prop} {A B : Shape} {d : Bool} {M : Finset V}
    (h : Both R A B d M) (rightRoot : Bool) :
    ∃ z ∈ M, Copy (rootedAt A B d rightRoot) V R z := by
  obtain ⟨f,ar,l,r⟩ := h
  refine ⟨f (rootedAt A B d rightRoot).root,?_,f,rfl,ar⟩
  cases rightRoot <;> assumption

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks

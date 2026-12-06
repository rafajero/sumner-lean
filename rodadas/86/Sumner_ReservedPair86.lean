import Sumner_SiblingSwap86

namespace SumnerLocal.ThreeArmBounds.Pivot.Round86
open Finset MixedBrooms SinkExtension Attachment.Graft
open Round85.LastLeaf
open scoped Classical
variable {X V : Type} [Fintype X] [Fintype V]

/-- This hypothesis concerns only the pruned graph in the host minus the two sites. -/
def AvoidsPairs (D : X → X → Prop) (R : V → V → Prop) (p : X) : Prop :=
  ∀ a b : V, a≠b → ∃ f : X ↪ V, Rooted D R p (f p) f ∧ a∈LeafHall.free f ∧ b∈LeafHall.free f

/-- In a minimal counterexample the inductive bound on the pruning supplies the hypothesis.
A previously proved bound for this particular pruning works as well. -/
theorem avoids_of_universal {D : X → X → Prop} {R : V → V → Prop} (p : X)
    (tour : Tournament R) {M : ℕ} (bound : Universal D M) (size : M+2≤Fintype.card V) :
    AvoidsPairs D R p := by
  classical
  intro a b ab
  let S : Finset V := ({a,b} : Finset V)ᶜ
  let T (u v : S) := R u.val v.val
  have law : Tournament T := by
    intro u v; change R u.val v.val ↔ u≠v ∧ ¬R v.val u.val
    rw [tour]; exact and_congr_left (fun _ => not_congr Subtype.ext_iff.symm)
  have sz : M≤Fintype.card S := by
    rw [Fintype.card_coe]
    simp only [S,card_compl,card_insert_of_not_mem (show a∉({b} : Finset V) from by simpa using ab),card_singleton]
    omega
  obtain ⟨g,legal⟩ := bound T law sz
  let f := g.trans (Function.Embedding.subtype _)
  have fresh (z : V) (hz : z∈({a,b} : Finset V)) : z∈LeafHall.free f := by
    apply (LeafHall.mem_free f z).mpr
    intro i e
    change (g i).val=z at e
    apply (mem_compl.mp (g i).property)
    rw [e]; exact hz
  exact ⟨f,⟨rfl,legal⟩,fresh a (by simp),fresh b (by simp)⟩

/-- Parent positions that are attained and meet the candidate degree bound. -/
noncomputable def eligible (D : X → X → Prop) (R : V → V → Prop) (p : X) (b : Bool)
    (L : ℕ) : Finset V := (parents D R p).filter (fun v => L≤(opposite R b v).card)

def CoversPairs (T : V → V → Prop) (P : Finset V) : Prop :=
  ∀ a c : V, a≠c → ∃ v∈P, T a v ∧ T c v

theorem degree_of_failure {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    {v : V} {f : X ↪ V} (tour : Tournament R) (h : Rooted D R p v f)
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) :
    Fintype.card V-Fintype.card X+(opposite D b p).card ≤ (opposite R b v).card := by
  by_contra! small
  obtain ⟨e,_,ok⟩ := extend_here h (fits_of_degree tour h small)
  exact no ⟨e,ok⟩

/-- The same copy avoids both vertices and witnesses that its parent is attainable. -/
theorem reserved_pair {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (avoid : AvoidsPairs D R p)
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) (L : ℕ)
    (lower : ∀ (f : X ↪ V), Rooted D R p (f p) f → L≤(opposite R b (f p)).card)
    (a c : V) (ne : a≠c) :
    ∃ f : X ↪ V, Rooted D R p (f p) f ∧ a∈LeafHall.free f ∧ c∈LeafHall.free f ∧
      f p∈eligible D R p b L ∧ orient R b a (f p) ∧ orient R b c (f p) := by
  classical
  obtain ⟨f,h,ha,hc⟩ := avoid a c ne
  have wrong := free_subset_opposite tour no h
  exact ⟨f,h,ha,hc,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨f,h⟩⟩,lower f h⟩,
    (mem_filter.mp (wrong ha)).2,(mem_filter.mp (wrong hc)).2⟩

theorem pair_coverage {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (avoid : AvoidsPairs D R p)
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) :
    CoversPairs (orient R b) (eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card)) := by
  intro a c ne
  obtain ⟨f,_,_,_,mem,ha,hc⟩ := reserved_pair tour avoid no _ (fun _ h => degree_of_failure tour h no) a c ne
  exact ⟨f p,mem,ha,hc⟩

/-- Using the two reserved sites also supplies the spare site required by the
additional disjoint sibling-pair count, even at a different parent for each pair. -/
theorem coverage_with_siblings {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (avoid : AvoidsPairs D R p)
    (t : ℕ) (s : Fin t → Siblings D p)
    (apart : ∀ i j, i≠j → ∀ l, (l=(s i).plus ∨ l=(s i).minus) → ¬(l=(s j).plus ∨ l=(s j).minus))
    (no : ¬ Embeds (LeafTransfer.Add D p b 1) R) :
    CoversPairs (orient R b)
      (eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card+t)) := by
  classical
  intro a c ne
  obtain ⟨f,root,ha,hc⟩ := avoid a c ne
  have bound := siblings_degree tour root b ha t s apart no
  have wrong := free_subset_opposite tour no root
  exact ⟨f p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨f,root⟩⟩,bound⟩,
    (mem_filter.mp (wrong ha)).2,(mem_filter.mp (wrong hc)).2⟩

/-- Each vertex has at least three successors in a set covering every pair. -/
theorem three_successors {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (many : 1<Fintype.card V) (cover : CoversPairs T P) (a : V) :
    3≤(P.filter (T a)).card := by
  classical
  obtain ⟨u,_,v,_,uv⟩ := one_lt_card.mp (show 1<(univ : Finset V).card by simpa using many)
  have second : ∃ z, a≠z := by
    by_cases eq : a=u
    · exact ⟨v,eq ▸ uv⟩
    · exact ⟨u,eq⟩
  obtain ⟨s,as'⟩ := second
  obtain ⟨y,yp,ay,_⟩ := cover a s as'
  obtain ⟨z,zp,az,yz⟩ := cover a y ((tour _ _).mp ay).1
  obtain ⟨w,wp,aw,zw⟩ := cover a z ((tour _ _).mp az).1
  have yw : y≠w := fun e => ((tour _ _).mp yz).2 (e.symm ▸ zw)
  have card : ({y,z,w} : Finset V).card=3 := by
    simp [((tour _ _).mp yz).1,yw,((tour _ _).mp zw).1]
  rw [← card]
  apply card_le_card
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact mem_filter.mpr ⟨yp,ay⟩
  · exact mem_filter.mpr ⟨zp,az⟩
  · exact mem_filter.mpr ⟨wp,aw⟩

/-- A pair-cover needs seven vertices, independently of the host's order. -/
theorem seven_of_coverage {T : V → V → Prop} (tour : Tournament T) {P : Finset V}
    (many : 1<Fintype.card V) (cover : CoversPairs T P) : 7≤P.card := by
  classical
  obtain ⟨a,_,c,_,ac⟩ := one_lt_card.mp (show 1<(univ : Finset V).card by simpa using many)
  obtain ⟨v,vm,_,_⟩ := cover a c ac
  have pos := card_pos.mpr (show P.Nonempty from ⟨v,vm⟩)
  by_contra! small
  obtain ⟨z,hz,inc,_⟩ := Attachment.degrees_on T tour P (P.card-3) 0 (by omega)
  change P.card-3≤(P.filter (fun j => T j z)).card at inc
  let I := P.filter (fun j => T j z)
  let O := P.filter (T z)
  have dis : Disjoint I O := by
    apply disjoint_left.mpr; intro w hi ho
    exact ((tour _ _).mp (mem_filter.mp hi).2).2 (mem_filter.mp ho).2
  have sub : I∪O⊆P.erase z := by
    intro w hw
    rcases mem_union.mp hw with hi|ho
    · obtain ⟨hp,arc⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨((tour _ _).mp arc).1,hp⟩
    · obtain ⟨hp,arc⟩ := mem_filter.mp ho
      exact mem_erase.mpr ⟨((tour _ _).mp arc).1.symm,hp⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at le
  have ho : 3≤O.card := three_successors tour many cover z
  change P.card-3≤I.card at inc
  omega

theorem finish_of_six {D : X → X → Prop} {R : V → V → Prop} {p : X} {b : Bool}
    (tour : Tournament R) (many : 1<Fintype.card V) (avoid : AvoidsPairs D R p)
    (few : (eligible D R p b (Fintype.card V-Fintype.card X+(opposite D b p).card)).card≤6) :
    Embeds (LeafTransfer.Add D p b 1) R := by
  by_contra no
  have bound := seven_of_coverage (orient_law tour b) many (pair_coverage tour avoid no)
  omega

end SumnerLocal.ThreeArmBounds.Pivot.Round86

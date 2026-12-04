import Sumner_RootDegrees

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge
open Finset Graft
variable {V : Type} [Fintype V]

/-- The only new edge is between the two roots. If d is true it goes from A to B. -/
noncomputable def joined (A B : Shape) (d : Bool) : Shape :=
  ⟨A.Nodes ⊕ B.Nodes,inferInstance,.inr B.root,fun i j =>
    (∃ a b, i = .inl a ∧ j = .inl b ∧ A.arc a b) ∨
    (∃ a b, i = .inr a ∧ j = .inr b ∧ B.arc a b) ∨
    orient (fun x y => x = .inl A.root ∧ y = .inr B.root) d i j⟩

theorem order (A B : Shape) (d : Bool) :
    Fintype.card (joined A B d).Nodes = Fintype.card A.Nodes + Fintype.card B.Nodes := by
  simp [joined]

/-- Preserve all old arcs and the bridge, and place at least one bridge endpoint in M. -/
def Marked (R : V → V → Prop) (A B : Shape) (d : Bool) (M : Finset V) : Prop :=
  ∃ f : (A.Nodes ⊕ B.Nodes) ↪ V, (∀ i j, (joined A B d).arc i j → R (f i) (f j)) ∧
    (f (.inl A.root) ∈ M ∨ f (.inr B.root) ∈ M)

theorem forget_mark {R : V → V → Prop} {A B : Shape} {d : Bool} {M : Finset V}
    (h : Marked R A B d M) : ∃ z, Copy (joined A B d) V R z := by
  obtain ⟨f,arcs,_⟩ := h
  exact ⟨f (.inr B.root),f,rfl,arcs⟩

private theorem pack {R : V → V → Prop} {A B : Shape} {d : Bool} {M : Finset V}
    (a : A.Nodes ↪ V) (b : B.Nodes ↪ V) (sep : ∀ i j, a i ≠ b j)
    (ar : ∀ i j, A.arc i j → R (a i) (a j)) (br : ∀ i j, B.arc i j → R (b i) (b j))
    (link : orient R d (a A.root) (b B.root)) (marked : a A.root ∈ M ∨ b B.root ∈ M) :
    Marked R A B d M := by
  refine ⟨combine a b sep,?_,marked⟩
  rintro i j (⟨x,y,rfl,rfl,xy⟩|⟨x,y,rfl,rfl,xy⟩|xy)
  · exact ar x y xy
  · exact br x y xy
  · cases d <;> obtain ⟨rfl,rfl⟩ := xy <;> exact link

/-- Each pattern excludes at most its mark budget minus one possible roots.
Thus a large enough prescribed set contains a vertex feasible for both. -/
theorem common_root {P Q : Pattern} {m q NA NB : ℕ}
    (left : Guaranteed P m NA) (right : Guaranteed Q q NB)
    (R : V → V → Prop) (ht : Tournament R) (M : Finset V)
    (marks : m+q ≤ M.card+1) (ra : NA ≤ Fintype.card V) (rb : NB ≤ Fintype.card V) :
    ∃ z ∈ M, P V R z ∧ Q V R z := by
  classical
  let bad := M.filter (fun v => ¬ P V R v)
  have small : bad.card < m := by
    by_contra h
    obtain ⟨z,hz,ok⟩ := left V R ht bad (by omega) ra
    exact (mem_filter.mp hz).2 ok
  have sub : bad ⊆ M := filter_subset _ _
  have enough : q ≤ (M \ bad).card := by rw [card_sdiff sub]; omega
  obtain ⟨z,hz,hq⟩ := right V R ht (M \ bad) enough rb
  obtain ⟨zm,zb⟩ := mem_sdiff.mp hz
  exact ⟨z,zm,by by_contra h; exact zb (mem_filter.mpr ⟨zm,h⟩),hq⟩

/-- Having selected an embedding e of the remainder, reserve its whole image.
H specifies the required direction from its attachment vertex to the new tip. -/
theorem attach {X : Type} [Fintype X] {A : Shape} {m N : ℕ}
    (good : Guaranteed (Copy A) m N) (R H : V → V → Prop)
    (ht : Tournament R) (law : Tournament H) (e : X ↪ V) (j : X)
    (space : N + Fintype.card X ≤ Fintype.card V)
    (degree : m + Fintype.card X ≤ (nb H (e j)).card+1) :
    ∃ f : A.Nodes ↪ V, (∀ i k, A.arc i k → R (f i) (f k)) ∧
      H (e j) (f A.root) ∧ ∀ i k, e i ≠ f k := by
  classical
  let used := univ.map e
  let D := usedᶜ
  let P := nb H (e j)
  have count : used.card = Fintype.card X := by simp [used]
  have ej : e j ∈ used := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  have sub : P ∩ used ⊆ used.erase (e j) := by
    intro v hv
    obtain ⟨vp,vu⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨((law _ _).mp ((mem_nb H (e j) v).mp vp)).1.symm,vu⟩
  have bound := card_le_card sub
  rw [card_erase_of_mem ej,count] at bound
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨j⟩
  have rem := card_sdiff_add_card_inter P used
  have marks : m ≤ (restrictMarks D P).card := by
    rw [card_restrict,show D ∩ P = P \ used by ext x; simp [D,and_comm]]
    change m+Fintype.card X ≤ P.card+1 at degree; omega
  have room : N ≤ Fintype.card {v // v ∈ D} := by
    rw [Fintype.card_coe,show D = usedᶜ from rfl,card_compl,count]; omega
  let rel (v w : {x // x ∈ D}) := R v.val w.val
  obtain ⟨t,tm,f,root,arcs⟩ := good _ rel (induced ht D) (restrictMarks D P) marks room
  let val : {v // v ∈ D} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨f.trans val,arcs,?_,?_⟩
  · change H (e j) (f A.root).val
    rw [root]; exact (mem_nb H (e j) t.val).mp (mem_filter.mp tm).2
  · intro i k eq
    apply (mem_compl.mp (f k).property)
    exact mem_map.mpr ⟨i,mem_univ _,eq⟩

/-- Reserve the piece whose root has enough free neighbors for the other.
Both directions of the joining edge and arbitrary rooted remainders are allowed. -/
theorem marked_bridge {A B : Shape} {m q NA NB : ℕ}
    (left : Guaranteed (Copy A) m NA) (right : Guaranteed (Copy B) q NB)
    (R : V → V → Prop) (ht : Tournament R) (d : Bool) (M : Finset V)
    (marks : m+q ≤ M.card+1)
    (spaceA : NA + Fintype.card B.Nodes ≤ Fintype.card V)
    (spaceB : NB + Fintype.card A.Nodes ≤ Fintype.card V)
    (balance : Fintype.card A.Nodes + Fintype.card B.Nodes + m + q ≤ Fintype.card V+2) :
    Marked R A B d M := by
  obtain ⟨z,zm,⟨a,atZ,ar⟩,⟨b,btZ,br⟩⟩ :=
    common_root left right R ht M marks (by omega) (by omega)
  let H := orient R d
  have hH : Tournament H := orient_law ht d
  by_cases rich : q + Fintype.card A.Nodes ≤ (nb H z).card+1
  · obtain ⟨b',br',link,sep⟩ := attach right R H ht hH a A.root spaceB (atZ ▸ rich)
    exact pack a b' sep ar br' link (Or.inl (atZ ▸ zm))
  · have total := RootDegrees.degree_total H hH z
    have back : m + Fintype.card B.Nodes ≤ (nb (rev H) z).card+1 := by omega
    have hrev : Tournament (rev H) := orient_law hH false
    obtain ⟨a',ar',link,sep⟩ := attach left R (rev H) ht hrev b B.root spaceA (btZ ▸ back)
    exact pack a' b (fun i j => (sep j i).symm) ar' br link (Or.inr (btZ ▸ zm))

/-- A sufficient marked-root condition for a one-edge reduction at Sumner's order. -/
theorem sumner_bridge {A B : Shape} {m q NA NB : ℕ}
    (left : Guaranteed (Copy A) m NA) (right : Guaranteed (Copy B) q NB)
    (budgets : m+q ≤ Fintype.card A.Nodes+Fintype.card B.Nodes)
    (cutA : NA+Fintype.card B.Nodes+2 ≤ 2*(Fintype.card A.Nodes+Fintype.card B.Nodes))
    (cutB : NB+Fintype.card A.Nodes+2 ≤ 2*(Fintype.card A.Nodes+Fintype.card B.Nodes))
    (R : V → V → Prop) (ht : Tournament R) (d : Bool)
    (host : 2*(Fintype.card A.Nodes+Fintype.card B.Nodes)-2 ≤ Fintype.card V) :
    ∃ z, Copy (joined A B d) V R z := by
  have pa : 0 < Fintype.card A.Nodes := Fintype.card_pos_iff.mpr ⟨A.root⟩
  have pb : 0 < Fintype.card B.Nodes := Fintype.card_pos_iff.mpr ⟨B.root⟩
  apply forget_mark (M:=univ)
  apply marked_bridge left right R ht d
  · simp only [card_univ]; omega
  all_goals omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge

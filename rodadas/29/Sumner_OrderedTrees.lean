import Sumner_MedianPositions

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite

/-- A finite rooted tree with a linear order on the children of each vertex. -/
structure Plan where
  Node : Type
  finite : Fintype Node
  root : Node
  parent : Node → Node
  root_parent : parent root=root
  serial : Node ↪ ℕ
  first : serial root=0
  prior : ∀ y, y≠root → serial (parent y)<serial y
  kids : Node → List Node
  nodup : ∀ x, (kids x).Nodup
  mem : ∀ x y, y∈kids x ↔ Greedy.Child parent root x y

attribute [instance] Plan.finite

namespace Plan
def Rule (A : Plan) {U : Type} (R : U → U → Prop) (x : A.Node) (f : A.Node → U) : Prop :=
  (∀ y ∈ A.kids x, R (f x) (f y)) ∧ List.Chain' (fun a b => R (f a) (f b)) (A.kids x)

private theorem rule_local (A : Plan) (E : ℕ → ℕ → Prop) :
    Greedy.Local A.parent A.root (A.Rule E) := by
  intro x a b atX eq ok
  have same : (A.kids x).map a = (A.kids x).map b := by
    apply List.map_congr; intro y hy; exact eq _ ((A.mem x y).mp hy)
  refine ⟨fun y hy => by rw [← atX,← eq y ((A.mem x y).mp hy)]; exact ok.1 y hy,?_⟩
  apply (List.chain'_map b).mp
  rw [← same]; exact (List.chain'_map a).mpr ok.2

private theorem rule_label (A : Plan) (E : ℕ → ℕ → Prop) (law : Tournament E) :
    Greedy.CanLabel A.parent A.root E (A.Rule E) := by
  classical
  intro x i S sz avail
  let K := A.kids x
  obtain ⟨L,perm,best⟩ := Median.best_exists E S.toList
  have chain := Median.chain law _ (perm.nodup_iff.mpr S.nodup_toList) best
  have matchSet : K.toFinset = univ.filter (Greedy.Child A.parent A.root x) := by
    ext y; simp [K,A.mem]
  have lens : K.length=L.length := by
    rw [← List.toFinset_card_of_nodup (A.nodup x),matchSet,perm.length_eq,Finset.length_toList,sz]
    simpa using (Fintype.card_subtype (Greedy.Child A.parent A.root x)).symm
  let a (y : A.Node) := if m : y∈K then L.get (Fin.cast lens (List.mem_iff_get.mp m).choose) else 0
  have entry (j : Fin K.length) : a (K.get j) = L.get (Fin.cast lens j) := by
    have m := List.get_mem K j.val j.isLt
    simp only [a,dif_pos m]
    rw [List.nodup_iff_injective_get.mp (A.nodup x) (List.mem_iff_get.mp m).choose_spec]
  have allL : K.map a=L := by
    apply List.ext_get (by simpa using lens)
    intro j ha hb
    rw [List.get_map]; exact entry ⟨j,by simpa using ha⟩
  have dest (y : ℕ) : y∈L ↔ y∈S := by simpa using (perm.mem_iff (a:=y))
  have source (y) : y∈K ↔ Greedy.Child A.parent A.root x y := A.mem x y
  refine ⟨a,⟨?_,?_,?_⟩,?_⟩
  · intro y hy; apply (dest _).mp; rw [← allL]
    exact List.mem_map_of_mem a ((source _).mpr hy)
  · intro u hu v hv same
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((source _).mpr hu)
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((source _).mpr hv)
    rw [entry,entry] at same
    have e := List.nodup_iff_injective_get.mp (perm.nodup_iff.mpr S.nodup_toList) same
    exact congrArg K.get (Fin.ext (congrArg (fun z : Fin L.length => z.val) e))
  · intro j hj
    have m := (dest _).mpr hj; rw [← allL] at m
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp m
    exact ⟨y,(source _).mp hy,eq⟩
  · intro b bx same
    have maps : K.map b = L := by rw [← allL]; apply List.map_congr; intro y hy; exact same _ ((source y).mp hy)
    refine ⟨?_,(List.chain'_map b).mp (maps ▸ chain)⟩
    intro y hy
    have yl : b y ∈ L := maps ▸ List.mem_map_of_mem b hy
    rw [bx]; exact (avail _ ((dest _).mp yl)).2

noncomputable def tips (A : Plan) : Finset A.Node := by classical exact univ.filter (fun v => A.kids v=[])
@[simp] theorem mem_tips (A : Plan) (v : A.Node) : v ∈ A.tips ↔ A.kids v=[] := by classical simp [tips]

theorem embed (A : Plan) {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : Fintype.card A.Node+A.tips.card ≤ Fintype.card V+1) :
    ∃ f : A.Node ↪ V, ∀ x, A.Rule R x f := by
  classical
  have endNode : A.tips.Nonempty := by
    obtain ⟨v,_,top⟩ := exists_max_image (univ : Finset A.Node) A.serial ⟨A.root,mem_univ _⟩
    refine ⟨v,(mem_tips A v).mpr ?_⟩
    by_contra notNil
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ notNil
    obtain ⟨yr,par⟩ := (A.mem _ _).mp hy
    have lt := A.prior _ yr; rw [par] at lt
    exact (Nat.not_lt_of_ge (top y (mem_univ _))) lt
  have pos := card_pos.mpr endNode
  have n := Fintype.card_pos_iff.mpr (show Nonempty A.Node from ⟨A.root⟩)
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,E,law,tail,feedback,inj,real⟩ := Greedy.ordered_host R ht
  obtain ⟨L⟩ := Greedy.schedule A.root_parent tail (A.rule_local E) (A.rule_label E law)
    A.serial A.first A.prior (Fintype.card V)
  have leafEq : univ.filter (Greedy.Leaf A.parent A.root) = A.tips := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_tips,Greedy.Leaf]
    constructor
    · intro missing
      by_contra hn
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
      exact missing ⟨y,(A.mem _ _).mp hy⟩
    · rintro hn ⟨y,hy⟩
      have m := (A.mem _ _).mpr hy; simp [hn] at m
  have inHost := Greedy.fits L feedback (by simpa only [leafEq] using room)
  let f : A.Node ↪ V := ⟨fun y => v (L.time y),fun a b eq => L.time.injective (inj _ _ (inHost a) (inHost b) eq)⟩
  refine ⟨f,fun x => ?_⟩
  obtain ⟨ar,path⟩ := L.fired x (inHost x)
  refine ⟨fun y hy => real _ _ (inHost x) (inHost y) (ar _ hy),?_⟩
  exact List.Chain'.imp (fun {a b} h => real _ _ (inHost a) (inHost b) h) path

end Plan
end SumnerLocal.ThreeArmBounds

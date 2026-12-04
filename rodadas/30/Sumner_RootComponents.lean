import Sumner_OrderedTrees

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical

/-- Build a plan from a parent map and any strictly increasing rank. Ties between
unrelated vertices are broken by a finite enumeration. -/
noncomputable def Plan.fromParent {X : Type} [Fintype X] (r : X) (p : X → X)
    (rank : X → ℕ) (pr : p r = r) (ltp : ∀ x, x ≠ r → rank (p x) < rank x) : Plan := by
  classical
  let i := Fintype.equivFin X
  let N := Fintype.card X
  let b (x : X) := rank x * N + (i x).val
  have sep {x y : X} (lt : rank x < rank y) : b x < b y := by
    have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    have h' : (i x).val < N := (i x).isLt
    dsimp only [b]; omega
  let s (x : X) := if x = r then 0 else b x + 1
  refine ⟨X,inferInstance,r,p,pr,⟨s,?_⟩,by change s r=0; simp [s],?_,
    fun x => (univ.filter (Greedy.Child p r x)).toList,fun _ => nodup_toList _,?_⟩
  · intro x y h
    by_cases xr : x=r <;> by_cases yr : y=r <;> simp [s,xr,yr] at h
    · exact xr.trans yr.symm
    · rcases lt_trichotomy (rank x) (rank y) with lt|eq|gt
      · exact False.elim ((sep lt).ne h)
      · apply i.injective; apply Fin.ext; simpa [b,eq] using h
      · exact False.elim ((sep gt).ne h.symm)
  · intro x hx
    by_cases hp : p x=r
    · simp [s,hx,hp]
    · simpa [s,hx,hp] using sep (ltp x hx)
  · simp

/-- An arbitrary finite rooted tree with an orientation on each parent edge.
The boolean at the root is ignored. -/
structure SignedTree where
  tree : Plan
  up : tree.Node → Bool

namespace SignedTree
abbrev X (T : SignedTree) := T.tree.Node
abbrev root (T : SignedTree) := T.tree.root
abbrev par (T : SignedTree) := T.tree.parent

def Source (T : SignedTree) := ∀ x, x ≠ T.root → T.par x = T.root → T.up x = true
def Back (T : SignedTree) (p x : T.X) := x ≠ T.root ∧ T.par x=p ∧ T.up x=false
def Arc (T : SignedTree) (u v : T.X) :=
  (v ≠ T.root ∧ T.par v=u ∧ T.up v=true) ∨ T.Back v u

def Paths (T : SignedTree) := ∀ p x y, T.Back p x → T.Back p y → x=y

/-- First vertex encountered on the path to the root whose incoming parent
edge is forward, or the root if that path contains only backward edges. -/
noncomputable def head (T : SignedTree) (x : T.X) : T.X :=
  if _hr : x=T.root then x else if T.up x then x else T.head (T.par x)
termination_by T.tree.serial x
decreasing_by exact T.tree.prior x _hr

theorem head_root (T : SignedTree) : T.head T.root=T.root := by rw [head]; simp

theorem head_up (T : SignedTree) {x : T.X} (hu : T.up x=true) : T.head x=x := by
  rw [head]; split <;> simp_all

theorem head_back (T : SignedTree) {x : T.X} (hr : x≠T.root) (hu : T.up x=false) :
    T.head x=T.head (T.par x) := by rw [head]; simp [hr,hu]

theorem head_info (T : SignedTree) (src : T.Source) (x : T.X) :
    T.head (T.head x)=T.head x ∧ T.tree.serial (T.head x) ≤ T.tree.serial x ∧
    (T.head x=T.root ↔ x=T.root) := by
  by_cases hr : x=T.root
  · subst x; simp [T.head_root]
  cases hu : T.up x with
  | true => simp [T.head_up hu]
  | false =>
    have hp : T.par x≠T.root := fun e => Bool.noConfusion ((src x hr e).symm.trans hu)
    obtain ⟨fixed,rank,root⟩ := T.head_info src (T.par x)
    rw [T.head_back hr hu]
    exact ⟨fixed,rank.trans (T.tree.prior x hr).le,iff_of_false (fun h => hp (root.mp h)) hr⟩
termination_by T.tree.serial x
decreasing_by exact T.tree.prior x hr

abbrev Heads (T : SignedTree) := {h : T.X // T.head h=h}
abbrev Part (T : SignedTree) (h : T.Heads) := {x : T.X // T.head x=h.val}

noncomputable def block (T : SignedTree) (src : T.Source) (x : T.X) : T.Heads :=
  ⟨T.head x,(T.head_info src x).1⟩

private theorem is_back (T : SignedTree) {h : T.Heads} {x : T.Part h}
    (ne : x.val ≠ h.val) : x.val≠T.root ∧ T.up x.val=false := by
  constructor
  · intro e; apply ne; simpa only [e,T.head_root] using x.property
  · cases hu : T.up x.val
    · rfl
    · exact False.elim (ne ((T.head_up hu).symm.trans x.property))

noncomputable def component (T : SignedTree) (h : T.Heads) : Plan := by
  classical
  let r : T.Part h := ⟨h.val,h.property⟩
  let p (x : T.Part h) : T.Part h := if e : x.val=h.val then r else
    ⟨T.par x.val,by
      have b := is_back (T:=T) (x:=x) e
      exact (T.head_back b.1 b.2).symm.trans x.property⟩
  apply Plan.fromParent r p (fun x => T.tree.serial x.val)
  · simp [p,r]
  · intro x hx
    have ne : x.val≠h.val := fun e => hx (Subtype.ext e)
    simpa [p,ne] using T.tree.prior x.val (is_back (T:=T) (x:=x) ne).1

theorem part_child (T : SignedTree) (h : T.Heads) (u v : T.Part h) :
    Greedy.Child (T.component h).parent (T.component h).root u v ↔ T.Back u.val v.val := by
  classical
  by_cases e : v.val=h.val
  · have er : v = (⟨h.val,h.property⟩ : T.Part h) := Subtype.ext e
    constructor
    · exact fun hv => False.elim (hv.1 er)
    · intro hv
      have same : T.head v.val=v.val := v.property.trans e.symm
      have low := (T.tree.prior _ hv.1)
      -- A non-root fixed head has a forward parent edge.
      rw [head] at same
      rw [dif_neg hv.1,if_neg (by simp [hv.2.2])] at same
      have le : ∀ x, T.tree.serial (T.head x) ≤ T.tree.serial x := by
        intro x
        induction x using (measure (fun a : T.X => T.tree.serial a)).wf.induction with
        | h x ih =>
          by_cases xr : x=T.root
          · subst x; rw [T.head_root]
          cases hx : T.up x
          · rw [T.head_back xr hx]; exact (ih _ (T.tree.prior _ xr)).trans (T.tree.prior _ xr).le
          · rw [T.head_up hx]
      have bad := le (T.par v.val)
      rw [same] at bad
      exact False.elim ((Nat.not_lt_of_ge bad) low)
  · have b := is_back (T:=T) (x:=v) e
    change (v ≠ ⟨h.val,h.property⟩ ∧ (if _ : v.val=h.val then _ else _) = u) ↔ _
    rw [dif_neg e]
    exact ⟨fun q => ⟨b.1,congrArg Subtype.val q.2,b.2⟩,
      fun q => ⟨fun eq => e (congrArg Subtype.val eq),Subtype.ext q.2.1⟩⟩

end SignedTree

/-- If the parent map is injective on non-root vertices, there is at most
one terminal vertex: its image has n-1 distinct nonterminals. -/
theorem Plan.unary_tips (A : Plan)
    (single : ∀ p x y, Greedy.Child A.parent A.root p x →
      Greedy.Child A.parent A.root p y → x=y) : A.tips.card ≤ 1 := by
  classical
  let f (x : {x : A.Node // x≠A.root}) : {v : A.Node // v∉A.tips} :=
    ⟨A.parent x,fun m => by
      have child := (A.mem _ _).mpr (show Greedy.Child A.parent A.root (A.parent x) x from ⟨x.2,rfl⟩)
      rw [(A.mem_tips _).mp m] at child
      exact List.not_mem_nil _ child⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (single _ _ _ ⟨x.2,rfl⟩ ⟨y.2,(congrArg Subtype.val eq).symm⟩)
  have H := Fintype.card_le_of_injective f inj
  have total := A.tips.card_le_univ
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Fintype.card_coe] at H
  omega

theorem SignedTree.path_tips (T : SignedTree) (paths : T.Paths) (h : T.Heads) :
    (T.component h).tips.card ≤ 1 := by
  apply Plan.unary_tips
  intro p x y hx hy
  exact Subtype.ext (paths _ _ _ ((T.part_child h p x).mp hx) ((T.part_child h p y).mp hy))

end SumnerLocal.ThreeArmBounds

import Sumner_AllThreeLengths

namespace SumnerLocal.ThreeArmBounds
open MixedBrooms
open MixedBrooms.Attachment.Turn.Labels
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open MixedBrooms.Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks

/-- Literal shape of the signed rooted-tree expression. Each join retains
the old arcs and adds exactly the specified edge between two distinct roots. -/
noncomputable def Tree.shape : Tree → Shape
  | .vertex => ⟨Unit,inferInstance,(),fun _ _ => False⟩
  | .join a b d => rootedAt a.shape b.shape d false

noncomputable def Tree.original (T : Tree) : Shape :=
  ⟨T.shape.Nodes,T.shape.finite,T.shape.root,fun u v => T.shape.arc v u⟩

theorem Tree.order (T : Tree) : Fintype.card T.original.Nodes=T.nodes := by
  induction T with
  | vertex => exact Fintype.card_unit
  | join a b _ ha hb =>
    change Fintype.card (a.original.Nodes ⊕ b.original.Nodes) = a.nodes+b.nodes
    rw [Fintype.card_sum,ha,hb]

/-- An injective interpretation of a literal subtree at the stated packet vertex. -/
structure View (T : Tree) (F : Figure) (z : F.plan.Node) where
  label : T.shape.Nodes ↪ F.plan.Node
  root_eq : label T.shape.root=z
  edges : ∀ i j, T.shape.arc i j → F.edge (label i) (label j)

abbrev Realizes (T : Tree) (F : Figure) := View T F F.plan.root

namespace View
noncomputable def point : Realizes .vertex Figure.vertex :=
  ⟨Function.Embedding.refl Unit,rfl,fun _ _ h => False.elim h⟩

noncomputable def left {T : Tree} {A : Figure} {z} (a : View T A z) (B : Figure) (p s : Bool) :
    View T (A.attach B p s) (Sum.inl z) :=
  ⟨a.label.trans Function.Embedding.inl,congrArg Sum.inl a.root_eq,a.edges⟩

noncomputable def right {T : Tree} {B : Figure} {z} (b : View T B z) (A : Figure) (p s : Bool) :
    View T (A.attach B p s) (Sum.inr z) :=
  ⟨b.label.trans Function.Embedding.inr,congrArg Sum.inr b.root_eq,b.edges⟩

noncomputable def merge {T U : Tree} {F : Figure} {x y : F.plan.Node}
    (a : View T F x) (b : View U F y) (sep : ∀ i j, a.label i≠b.label j) (d : Bool)
    (edge : orient F.edge d x y) : View (T.join U d) F x := by
  let e := combine a.label b.label sep
  refine ⟨e,a.root_eq,?_⟩
  apply (joined_arcs F.edge T.shape U.shape d e).mpr
  refine ⟨a.edges,b.edges,?_⟩
  change orient F.edge d (a.label T.shape.root) (b.label U.shape.root)
  rwa [a.root_eq,b.root_eq]

private theorem parent_edge (A B : Figure) (s : Bool) :
    (A.attach B true s).edge (Sum.inl A.plan.root) (Sum.inr B.plan.root) :=
  ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩

private theorem last_edge (A B C : Figure) (p s q : Bool) :
    ((A.attach B p s).attach C q true).edge (Sum.inl (Sum.inr B.plan.root)) (Sum.inr C.plan.root) := by
  classical
  refine ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
  change Sum.inr B.plan.root ∈ ((A.plan.kids A.plan.root).map (@Sum.inl A.plan.Node B.plan.Node) ++
    (if A.plan.root=A.plan.root then [Sum.inr B.plan.root] else [])).getLast?
  simp

noncomputable def forward {T U : Tree} {A B : Figure} (a : Realizes T A) (b : Realizes U B) :
    Realizes (.join T U true) (Figure.direct A B) :=
  merge (a.left B true false) (b.right A true false) (fun _ _ eq => by cases eq)
    true (parent_edge A B false)

noncomputable def reverseOne {T U W : Tree} {A B C : Figure}
    (a : Realizes T A) (b : Realizes U B) (c : Realizes W C) :
    Realizes (.join T (.join U W false) true) (Figure.reverseFork A B C) := by
  let AC := A.attach C false false
  let va := (a.left C false false).left B true true
  let vb := b.right AC true true
  let vc := (c.right A false false).left B true true
  let bc := merge vb vc (fun _ _ eq => by cases eq) false (last_edge A C B false false true)
  apply merge va bc _ true (parent_edge AC B true)
  rintro i (j|j) eq
  · cases eq
  · exact Sum.noConfusion (Sum.inl.inj eq)

noncomputable def reversePair {T U W Z : Tree} {A B C D : Figure} (a : Realizes T A)
    (b : Realizes U B) (c : Realizes W C) (d : Realizes Z D) :
    Realizes (.join T (.join U (.join W Z false) false) true) (Figure.reverseTwo A B C D) := by
  let AD := A.attach D false false
  let ADC := AD.attach C false true
  let va := ((a.left D false false).left C false true).left B true true
  let vd := ((d.right A false false).left C false true).left B true true
  let vc := (c.right AD false true).left B true true
  let vb := b.right ADC true true
  let cd := merge vc vd (fun _ _ eq => Sum.noConfusion (Sum.inl.inj eq)) false
    (show (ADC.attach B true true).edge (Sum.inl (Sum.inl (Sum.inr D.plan.root))) (Sum.inl (Sum.inr C.plan.root)) from last_edge A D C false false false)
  let bcd := merge vb cd (fun i j eq => by cases j <;> cases eq) false (last_edge AD C B false true true)
  apply merge va bcd _ true (parent_edge ADC B true)
  rintro i (j|j|j) eq
  · cases eq
  · exact Sum.noConfusion (Sum.inl.inj eq)
  · exact Sum.noConfusion (Sum.inl.inj (Sum.inl.inj eq))

noncomputable def firstFork : Realizes Tree.firstFork Figure.firstFork :=
  forward (reversePair point point (forward (forward point point) point) point) point

noncomputable def path {T : Tree} {A : Figure} (w : Realizes T A) (n : ℕ) :
    Realizes (Tree.liftPath T n) (Figure.path A n) := by
  induction n with
  | zero => exact w
  | succ n ih => exact forward point ih

private theorem shift (T : Tree) (r : ℕ) :
    Tree.liftPath (.join .vertex T true) r = Tree.liftPath T (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun a => Tree.join .vertex a true) ih

noncomputable def arm (o : Bool) (s r : ℕ) : Realizes (Tree.arm o s r) (Figure.arm o s r) := by
  let stem := path (forward point firstFork) s
  cases o
  · unfold Tree.arm; rw [← shift]
    exact path (forward point (forward (forward point stem) point)) r
  · unfold Tree.arm; rw [← shift]
    exact path (reverseOne point (forward point stem) point) r

noncomputable def family (k j c : Tree.Specs) (a b : Bool) :
    Realizes (Tree.family k j c a b) (Figure.family k j c a b) := by
  let K := arm k.outLeaf k.beforeFork k.afterFork
  let J := arm j.outLeaf j.beforeFork j.afterFork
  let C := arm c.outLeaf c.beforeFork c.afterFork
  cases a <;> cases b
  · exact forward (forward K J) C
  · exact forward C (forward K J)
  · exact forward J (forward K C)
  · exact reverseOne J K C
end View

/-- A copy of the original signed tree, including the original orientation,
in every tournament of order at least n+17. -/
theorem six_lengths (k j c : Tree.Specs) (toJ toC : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R)
    (room : 33+k.extra+j.extra+c.extra+17 ≤ Fintype.card V) :
    ∃ z, Copy (Tree.family k j c toJ toC).original V R z := by
  let w := View.family k j c toJ toC
  obtain ⟨_,f,_,ar⟩ := Figure.all_three k j c toJ toC R ht room
  let g := w.label.trans f
  exact ⟨g (Tree.family k j c toJ toC).shape.root,g,rfl,fun i j e => ar _ _ (w.edges j i e)⟩

theorem n_add_twentyfour (k j c : Tree.Specs) (toJ toC : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R)
    (room : 33+k.extra+j.extra+c.extra+24 ≤ Fintype.card V) :
    ∃ z, Copy (Tree.family k j c toJ toC).original V R z :=
  six_lengths k j c toJ toC R ht (by omega)

/-- The two choices of endpoint for the third arm recover the labelled
A,B,C convention of round 28. The booleans i,o still orient A→B and C→centre. -/
noncomputable def labelled (a b c : Tree.Specs) (i side o : Bool) :=
  (Tree.family (if side then b else a) (if side then a else b) c (i != side) (!o)).original

theorem labelled_bound (a b c : Tree.Specs) (i side o : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R)
    (room : 33+a.extra+b.extra+c.extra+17 ≤ Fintype.card V) :
    ∃ z, Copy (labelled a b c i side o) V R z := by
  apply six_lengths _ _ _ _ _ R ht
  cases side <;> simp <;> omega

theorem short_in_fifty (a b c i side o : Bool) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R) (room : 50 ≤ Fintype.card V) :
    ∃ z, Copy (labelled ⟨a,0,0⟩ ⟨b,0,0⟩ ⟨c,0,0⟩ i side o) V R z :=
  labelled_bound _ _ _ _ _ _ R ht room

theorem one_in_fiftyone (a b c : Tree.Specs) (i side o : Bool)
    (one : a.extra+b.extra+c.extra=1) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R) (room : 51 ≤ Fintype.card V) :
    ∃ z, Copy (labelled a b c i side o) V R z :=
  labelled_bound a b c i side o R ht (by omega)

end SumnerLocal.ThreeArmBounds

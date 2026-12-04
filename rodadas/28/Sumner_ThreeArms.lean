import Sumner_FixedPair

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks
open Graft
variable {V : Type}

/-- An explicit check that the joined graph has exactly the arcs of its pieces
and one bridge in the prescribed direction. This applies to arbitrary vertex maps. -/
theorem joined_arcs (R : V → V → Prop) (A B : Shape) (d : Bool) (f : (A.Nodes ⊕ B.Nodes) → V) :
    (∀ i j, (joined A B d).arc i j → R (f i) (f j)) ↔
    (∀ i j, A.arc i j → R (f (.inl i)) (f (.inl j))) ∧
    (∀ i j, B.arc i j → R (f (.inr i)) (f (.inr j))) ∧
    orient R d (f (.inl A.root)) (f (.inr B.root)) := by
  constructor
  · intro h
    refine ⟨fun i j e => h _ _ (Or.inl ⟨i,j,rfl,rfl,e⟩),
      fun i j e => h _ _ (Or.inr (Or.inl ⟨i,j,rfl,rfl,e⟩)),?_⟩
    cases d <;> apply h <;> exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · rintro ⟨a,b,edge⟩ i j (⟨x,y,rfl,rfl,xy⟩|⟨x,y,rfl,rfl,xy⟩|xy)
    · exact a x y xy
    · exact b x y xy
    · cases d <;> obtain ⟨rfl,rfl⟩ := xy <;> exact edge

/-- C is attached to the chosen endpoint of the A–B bridge. -/
noncomputable def three (A B C : Shape) (innerDir attachRight outerDir : Bool) : Shape :=
  joined C (rootedAt A B innerDir attachRight) outerDir

/-- The two independent directions and the choice of attachment endpoint are
checked against the flattened, labelled description of the three-piece tree. -/
theorem three_arcs (R : V → V → Prop) (A B C : Shape) (i s o : Bool)
    (f : (C.Nodes ⊕ (A.Nodes ⊕ B.Nodes)) → V) :
    (∀ u v, (three A B C i s o).arc u v → R (f u) (f v)) ↔
    (∀ u v, C.arc u v → R (f (.inl u)) (f (.inl v))) ∧
    (∀ u v, A.arc u v → R (f (.inr (.inl u))) (f (.inr (.inl v)))) ∧
    (∀ u v, B.arc u v → R (f (.inr (.inr u))) (f (.inr (.inr v)))) ∧
    orient R i (f (.inr (.inl A.root))) (f (.inr (.inr B.root))) ∧
    orient R o (f (.inl C.root)) (f (.inr (if s then Sum.inr B.root else Sum.inl A.root))) := by
  have pair := joined_arcs R A B i (fun j => f (.inr j))
  change (∀ u v, (joined C (rootedAt A B i s) o).arc u v → _) ↔ _
  rw [joined_arcs]
  constructor
  · rintro ⟨cc,ab,edge⟩
    obtain ⟨aa,bb,mid⟩ := pair.mp ab
    exact ⟨cc,aa,bb,mid,edge⟩
  · rintro ⟨cc,aa,bb,mid,edge⟩
    exact ⟨cc,pair.mpr ⟨aa,bb,mid⟩,edge⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired
open Graft Bridge.Blocks Finset
variable {V : Type} [Fintype V]

noncomputable abbrev triple (outer : Arm) (a b innerDir attachRight outerDir : Bool) : Shape :=
  three (model (shortArm a)) (model (shortArm b)) (model outer) innerDir attachRight outerDir

theorem triple_order (C : Arm) (a b i s o : Bool) :
    Fintype.card (triple C a b i s o).Nodes = 33+extra C := by
  change Fintype.card (Bridge.joined (model C) (shortPair a b i s) o).Nodes = _
  rw [Bridge.order,arm_order,short_pair_order]; omega

/-- One endpoint of the *new* bridge can still be marked. The endpoint of the
old bridge to which the third arm attaches has been fixed in advance. -/
theorem marked_three (C : Arm) (a b i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (M : Finset V) (marks : 32+extra C ≤ M.card)
    (room : 2*(33+extra C)-2 ≤ Fintype.card V) :
    Bridge.Marked R (model C) (shortPair a b i s) o M := by
  apply Bridge.marked_bridge (arm_marks C) (short_fixed a b i s) R ht o M
  · omega
  · rw [short_pair_order]; omega
  · rw [arm_order]; omega
  · rw [arm_order,short_pair_order]; omega

/-- The outer arm may have two independently chosen subdivision lengths. -/
theorem three_at_sumner (C : Arm) (a b i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (room : 2*(33+extra C)-2 ≤ Fintype.card V) :
    ∃ z, Copy (triple C a b i s o) V R z := by
  apply Bridge.forget_mark (M:=univ)
  exact marked_three C a b i s o R ht _ (by simp only [card_univ]; omega) room

/-- All three private-leaf orientations, both bridge directions, and the choice
of which tip receives the third arm are independent. -/
theorem thirtythree_in_sixtyfour (a b c i s o : Bool) (R : V → V → Prop) (ht : Tournament R)
    (room : 64 ≤ Fintype.card V) :
    ∃ z, Copy (triple (shortArm c) a b i s o) V R z :=
  three_at_sumner (shortArm c) a b i s o R ht (by simpa only [short_extra] using room)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired

import Sumner_RootComponents
import Sumner_PacketEmbedding

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical

/-- Two injections of the same finite set into a finite set differ by a
permutation of the latter. Unused labels can be assigned arbitrarily. -/
private theorem perm_on_images {U V : Type} [Fintype V] (a b : U ↪ V) :
    ∃ e : Equiv.Perm V, ∀ x, e (a x)=b x := by
  classical
  let d := (Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective b b.injective)
  let c := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl _ _ (Fintype.card_congr d))
  refine ⟨Equiv.subtypeCongr d c,?_⟩
  intro x
  have m : a x ∈ Set.range a := ⟨x,rfl⟩
  let left := Equiv.sumCompl (fun v => v ∈ Set.range a)
  let right := Equiv.sumCompl (fun v => v ∈ Set.range b)
  have pack : left (Sum.inl ⟨a x,m⟩)=a x := rfl
  have unpack : left.symm (a x)=Sum.inl ⟨a x,m⟩ := (congrArg left.symm pack).symm.trans (left.symm_apply_apply _)
  change right (Sum.map d c (left.symm (a x)))=_
  rw [unpack]
  change b ((Equiv.ofInjective a a.injective).symm ⟨a x,m⟩)=b x
  rw [Equiv.ofInjective_symm_apply]

namespace SignedTree

/-- Dummy vertices can be assigned to any non-root backward component. -/
structure Padding (T : SignedTree) where
  Extra : Type
  finite : Fintype Extra
  atHead : Extra → T.Heads
  nonroot : ∀ e, (atHead e).val≠T.root

attribute [instance] Padding.finite
variable {T : SignedTree}

namespace Padding
abbrev Y (P : T.Padding) := T.X ⊕ P.Extra
noncomputable def tag (P : T.Padding) (s : T.Source) : P.Y → T.Heads := Sum.elim (T.block s) P.atHead
abbrev Fiber (P : T.Padding) (s : T.Source) (h : T.Heads) := {z : P.Y // P.tag s z=h}

theorem root_tag (P : T.Padding) (s : T.Source) (z : P.Y) :
    (P.tag s z).val=T.root ↔ z=Sum.inl T.root := by
  cases z with
  | inl x => simpa only [Sum.inl.injEq] using (T.head_info s x).2.2
  | inr j => exact iff_of_false (P.nonroot j) (by simp)

noncomputable def flat (P : T.Padding) (s : T.Source) : Plan := by
  classical
  let p (z : P.Y) : P.Y := Sum.inl (T.par (P.tag s z).val)
  let d : P.Y → ℕ := Sum.elim T.tree.serial (fun _ => (univ : Finset T.X).sup T.tree.serial + 1)
  apply Plan.fromParent (Sum.inl T.root) p d
  · change Sum.inl (T.par (T.head T.root))=_
    rw [T.head_root]; exact congrArg Sum.inl T.tree.root_parent
  · intro z nz
    have earlier := T.tree.prior (P.tag s z).val (fun e => nz ((P.root_tag s z).mp e))
    cases z with
    | inl x => exact earlier.trans_le (T.head_info s x).2.1
    | inr j => exact Nat.lt_succ_of_le (le_sup (f:=T.tree.serial) (mem_univ _))

/-- Inclusion of the original component in its enlarged block of slots. -/
noncomputable def incl (P : T.Padding) (s : T.Source) (h : T.Heads) :
    T.Part h ↪ P.Fiber s h :=
  ⟨fun x => ⟨Sum.inl x.val,Subtype.ext x.property⟩,
    fun _ _ eq => Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq))⟩

def Inner (P : T.Padding) (u v : P.Y) : Prop :=
  match u,v with
  | Sum.inl a,Sum.inl b => T.Back b a
  | _,_ => False

theorem siblings (P : T.Padding) (s : T.Source) (u v : P.Y) (b : P.Inner u v) :
    ∃ p, Greedy.Child (P.flat s).parent (P.flat s).root p u ∧
      Greedy.Child (P.flat s).parent (P.flat s).root p v := by
  rcases u with a|j <;> rcases v with c|k
  all_goals try exact b.elim
  change T.Back c a at b
  have eq : T.head a=T.head c := b.2.1 ▸ T.head_back b.1 b.2.2
  have nc : c≠T.root := fun e => Bool.noConfusion ((s a b.1 (b.2.1.trans e)).symm.trans b.2.2)
  exact ⟨_,⟨fun e => b.1 (Sum.inl.inj e),rfl⟩,
    ⟨fun e => nc (Sum.inl.inj e),congrArg (fun z => Sum.inl (T.par z)) eq.symm⟩⟩

/-- The component arborescence needs its order plus its number of terminals
minus one slots; it is embedded in the reverse induced tournament. -/
def Capacity (P : T.Padding) (s : T.Source) := ∀ h : T.Heads,
  Fintype.card (T.Part h)+(T.component h).tips.card ≤ Fintype.card (P.Fiber s h)+1

theorem permutable (P : T.Padding) (s : T.Source) (cap : P.Capacity s) :
    (P.flat s).Permutable P.Inner := by
  classical
  intro R ht
  have localPerm (h : T.Heads) : ∃ e : Equiv.Perm (P.Fiber s h),
      ∀ (x y : T.Part h), T.Back y.val x.val →
        R (e (P.incl s h x)).val (e (P.incl s h y)).val := by
    let E (a b : P.Fiber s h) := R b.val a.val
    have law : Tournament E := tournament_reverse (tournament_pull ht Subtype.val_injective)
    obtain ⟨f,rule⟩ := (T.component h).embed E law (cap h)
    obtain ⟨e,same⟩ := perm_on_images (P.incl s h) f
    refine ⟨e,fun x y back => ?_⟩
    rw [same,same]
    exact (rule y).1 x (((T.component h).mem y x).mpr ((T.part_child h y x).mpr back))
  choose perm good using localPerm
  let tag := P.tag s
  let split := Equiv.sigmaFiberEquiv tag
  let e := split.symm.trans ((Equiv.sigmaCongrRight perm).trans split)
  have act (h : T.Heads) (x : P.Fiber s h) : e x.val = (perm h x).val := by
    have pack : split ⟨h,x⟩ = x.val := rfl
    change split ((Equiv.sigmaCongrRight perm) (split.symm x.val))=_
    rw [← pack,split.symm_apply_apply]; rfl
  have preserve (x : P.Y) : tag (e x)=tag x := by
    let z : P.Fiber s (tag x) := ⟨x,rfl⟩
    change tag (e z.val)=_
    rw [act]; exact (perm _ z).property
  have fixed : e (Sum.inl T.root)=Sum.inl T.root :=
    (P.root_tag s _).mp ((congrArg Subtype.val (preserve (Sum.inl T.root))).trans T.head_root)
  refine ⟨e,?_,?_⟩
  · intro p x
    change (e x≠Sum.inl T.root ∧ Sum.inl (T.par (tag (e x)).val)=p) ↔ _
    rw [preserve]
    exact and_congr_left (fun _ => not_congr ⟨fun q => e.injective (q.trans fixed.symm),
      fun q => q ▸ fixed⟩)
  · rintro (x|j) (y|k) b
    all_goals try exact b.elim
    change T.Back y x at b
    let h := T.block s y
    let a : T.Part h := ⟨x,(T.head_back b.1 b.2.2).trans (congrArg T.head b.2.1)⟩
    let c : T.Part h := ⟨y,rfl⟩
    change R (e (P.incl s h a).val) (e (P.incl s h c).val)
    rw [act,act]; exact good h a c b

theorem embed_original (P : T.Padding) (s : T.Source) (cap : P.Capacity s)
    {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (room : Fintype.card (P.flat s).Node+(P.flat s).tips.card ≤ Fintype.card V+1) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  obtain ⟨f,forward,backward⟩ := (P.flat s).embed_packets P.Inner (P.permutable s cap)
    (P.siblings s) R ht room
  refine ⟨Function.Embedding.inl.trans f,?_⟩
  intro u v arc
  rcases arc with ⟨nr,par,up⟩|back
  · apply forward
    exact ⟨fun eq => nr (Sum.inl.inj eq),
      congrArg Sum.inl ((congrArg T.par (T.head_up up)).trans par)⟩
  · exact backward (.inl u) (.inl v) back

end Padding
end SignedTree
end SumnerLocal.ThreeArmBounds

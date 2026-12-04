import Mathlib.Data.Fintype.Option
import Sumner_SharedPacking

namespace SumnerLocal.ThreeArmBounds
open Finset MixedBrooms
open scoped Classical BigOperators

/-- Two injections into a finite set that agree on colors up to their images
are related by a color-preserving permutation. -/
theorem permute_within_fibers {U V K : Type} [Fintype V] (color : V → K) (a b : U ↪ V)
    (same : ∀ x, color (b x)=color (a x)) :
    ∃ e : Equiv.Perm V, (∀ x, e (a x)=b x) ∧ ∀ y, color (e y)=color y := by
  classical
  have extend {I J : Type} [Fintype J] (i j : I ↪ J) : ∃ e : Equiv.Perm J, ∀ x, e (i x)=j x := by
    let d := (Equiv.ofInjective i i.injective).symm.trans (Equiv.ofInjective j j.injective)
    let c := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl _ _ (Fintype.card_congr d))
    refine ⟨Equiv.subtypeCongr d c,?_⟩
    intro x
    have m : i x ∈ Set.range i := ⟨x,rfl⟩
    let left := Equiv.sumCompl (fun v => v ∈ Set.range i)
    let right := Equiv.sumCompl (fun v => v ∈ Set.range j)
    have pack : left (Sum.inl ⟨i x,m⟩)=i x := rfl
    have unpack := (congrArg left.symm pack).symm.trans (left.symm_apply_apply _)
    change right (Sum.map d c (left.symm (i x)))=_
    rw [unpack]
    change j ((Equiv.ofInjective i i.injective).symm ⟨i x,m⟩)=j x
    rw [Equiv.ofInjective_symm_apply]
  let F (k : K) := {y : V // color y=k}
  let G (k : K) := {x : U // color (a x)=k}
  let i (k : K) : G k ↪ F k := ⟨fun x => ⟨a x.val,x.property⟩,
    fun _ _ eq => Subtype.ext (a.injective (congrArg Subtype.val eq))⟩
  let j (k : K) : G k ↪ F k := ⟨fun x => ⟨b x.val,(same x.val).trans x.property⟩,
    fun _ _ eq => Subtype.ext (b.injective (congrArg Subtype.val eq))⟩
  choose perm hit using fun k => extend (i k) (j k)
  let split := Equiv.sigmaFiberEquiv color
  let e := split.symm.trans ((Equiv.sigmaCongrRight perm).trans split)
  have act (k : K) (y : F k) : e y.val=(perm k y).val := by
    have pack : split ⟨k,y⟩=y.val := rfl
    change split ((Equiv.sigmaCongrRight perm) (split.symm y.val))=_
    rw [← pack,split.symm_apply_apply]; rfl
  refine ⟨e,?_,?_⟩
  · intro x
    let k := color (a x)
    let w : G k := ⟨x,rfl⟩
    exact (act k (i k w)).trans (congrArg Subtype.val (hit k w))
  · intro y
    let w : F (color y) := ⟨y,rfl⟩
    exact (congrArg color (act _ w)).trans (perm _ w).property

namespace SignedTree

/-- The singleton root has its own pool; every other head is grouped by its father. -/
noncomputable def owner (T : SignedTree) (h : T.Heads) : Option T.X :=
  if h.val=T.root then none else some (T.par h.val)

theorem owner_none (T : SignedTree) (h : T.Heads) : T.owner h=none ↔ h.val=T.root := by
  by_cases e : h.val=T.root <;> simp [owner,e]

theorem owner_parent (T : SignedTree) (h : T.Heads) : (T.owner h).getD T.root=T.par h.val := by
  by_cases e : h.val=T.root <;> simp [owner,e,T.tree.root_parent]

/-- All sibling components appear exactly once in the chosen order at their father. -/
structure Order (T : SignedTree) where
  lists : Option T.X → List T.Heads
  distinct : ∀ k, (lists k).Nodup
  mem : ∀ h k, h ∈ lists k ↔ T.owner h=k

namespace Order
variable {T : SignedTree}

/-- An order always exists; the embedding theorem also accepts any ordering
chosen to minimize the reserve. -/
noncomputable def ofTree (T : SignedTree) : Order T where
  lists := fun k => (univ.filter (fun h : T.Heads => T.owner h=k)).toList
  distinct := fun _ => nodup_toList _
  mem := by simp

theorem no_root_reserve (o : Order T) (s : T.Source) : T.reserve s (o.lists none)=0 := by
  apply Nat.eq_zero_of_le_zero
  exact T.reserve_le s _ 0 (fun h mem => (T.root_demand s h
    ((T.owner_none h).mp ((o.mem h none).mp mem))).le)

private theorem has_head (o : Order T) (s : T.Source) {k} (i : Fin (T.reserve s (o.lists k))) :
    ∃ h, h ∈ o.lists k := by
  cases eq : o.lists k with
  | nil =>
    have lt := (Nat.zero_le i.val).trans_lt i.isLt; rw [eq] at lt
    exact False.elim (Nat.not_lt_zero _ lt)
  | cons h L => exact ⟨h,List.mem_cons_self _ _⟩

noncomputable def padding (o : Order T) (s : T.Source) : T.Padding where
  Extra := Σ k : Option T.X, Fin (T.reserve s (o.lists k))
  finite := inferInstance
  atHead := fun ⟨_,i⟩ => Classical.choose (o.has_head s i)
  nonroot := by
    rintro ⟨k,i⟩ root
    have atK := (o.mem _ k).mp (Classical.choose_spec (o.has_head s i))
    have none := (T.owner_none _).mpr root
    have eq := atK.symm.trans none
    have lt := (Nat.zero_le i.val).trans_lt i.isLt
    rw [eq,o.no_root_reserve s] at lt
    exact Nat.not_lt_zero _ lt

noncomputable def total (o : Order T) (s : T.Source) := ∑ k, T.reserve s (o.lists k)

theorem extra_count (o : Order T) (s : T.Source) : Fintype.card (o.padding s).Extra=o.total s := by
  classical
  let B (k : Option T.X) := Fin (T.reserve s (o.lists k))
  have allPairs : (univ : Finset (Σ k,B k))=univ.sigma (fun k => (univ : Finset (B k))) := by
    ext z; simp
  simpa only [card_sigma,card_univ,Fintype.card_fin,B,total] using congrArg Finset.card allPairs

noncomputable def site (o : Order T) (s : T.Source) (z : (o.padding s).Y) :=
  T.owner ((o.padding s).tag s z)

noncomputable def slots (o : Order T) (s : T.Source) (k : Option T.X) : Finset (o.padding s).Y :=
  univ.filter (fun z => o.site s z=k)

theorem pool_room (o : Order T) (s : T.Source) (k : Option T.X) :
    (T.members s (o.lists k)).card + T.reserve s (o.lists k) ≤ (o.slots s k).card := by
  classical
  let U := T.members s (o.lists k)
  let reserve := T.reserve s (o.lists k)
  let S := o.slots s k
  let a (x : (↑U : Type)) : (↑S : Type) := ⟨.inl x.val,mem_filter.mpr
    ⟨mem_univ _, (o.mem _ k).mp ((T.mem_members s _ x.val).mp x.property)⟩⟩
  let b (j : Fin reserve) : (↑S : Type) := ⟨.inr ⟨k,j⟩,mem_filter.mpr
    ⟨mem_univ _, (o.mem _ k).mp (Classical.choose_spec (o.has_head s j))⟩⟩
  let f : ((↑U : Type) ⊕ Fin reserve) → (↑S : Type) := Sum.elim a b
  have inj : Function.Injective f := by
    rintro (x|i) (y|j) eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq)))
    · exact False.elim (Sum.noConfusion (congrArg Subtype.val eq))
    · exact False.elim (Sum.noConfusion (congrArg Subtype.val eq))
    · have eq' : (Sigma.mk k i : (o.padding s).Extra)=Sigma.mk k j :=
        Sum.inr.inj (congrArg Subtype.val eq)
      exact congrArg Sum.inr (sigma_mk_injective (β := fun l => Fin (T.reserve s (o.lists l))) eq')
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- A single permutation of the auxiliary tree realizes all backward arcs.
It can move a label to a different component of the same father. -/
theorem permutable (o : Order T) (s : T.Source) :
    ((o.padding s).flat s).Permutable (o.padding s).Inner := by
  classical
  let P := o.padding s
  let color := o.site s
  let key (x : T.X) := T.owner (T.block s x)
  intro R ht
  choose f packed using fun k => T.pack_components s (Sum.inl : T.X → P.Y) R ht
    (o.lists k) (o.distinct k) (o.slots s k) (o.pool_room s k)
  have belongs (x : T.X) : T.block s x ∈ o.lists (key x) := (o.mem _ _).mpr rfl
  let localImage (x : T.X) := f (key x) x
  have whereIs (x : T.X) : color (localImage x)=key x :=
    (mem_filter.mp ((packed (key x)).inside x (belongs x))).2
  let b : T.X ↪ P.Y := ⟨localImage,by
    intro x y eq
    have keyEq := (whereIs x).symm.trans ((congrArg color eq).trans (whereIs y))
    change f (key x) x=f (key y) y at eq
    rw [keyEq] at eq
    exact (packed (key y)).inj x y ((o.mem _ _).mpr keyEq) (belongs y) eq⟩
  obtain ⟨e,images,preserve⟩ := permute_within_fibers color Function.Embedding.inl b whereIs
  have fixed : e (.inl T.root)=.inl T.root := by
    apply (P.root_tag s _).mp
    apply (T.owner_none _).mp
    exact (preserve (.inl T.root)).trans ((T.owner_none _).mpr T.head_root)
  refine ⟨e,?_,?_⟩
  · intro p z
    have parEq := (T.owner_parent (P.tag s (e z))).symm.trans
      ((congrArg (fun k : Option T.X => k.getD T.root) (preserve z)).trans (T.owner_parent (P.tag s z)))
    change (e z≠Sum.inl T.root ∧ Sum.inl (T.par (P.tag s (e z)).val)=p) ↔ _
    rw [parEq]
    exact and_congr_left (fun _ => not_congr ⟨fun q => e.injective (q.trans fixed.symm),fun q => q ▸ fixed⟩)
  · rintro (x|i) (y|j) back
    all_goals try exact back.elim
    change T.Back y x at back
    change R (e (Function.Embedding.inl x)) (e (Function.Embedding.inl y))
    rw [images,images]
    have keyEq : key x=key y := congrArg T.owner (Subtype.ext
      ((T.head_back back.1 back.2.2).trans (congrArg T.head back.2.1)))
    change R (f (key x) x) (f (key y) y)
    rw [← keyEq]
    exact (packed (key x)).arcs x y (belongs x) back

theorem embed_original (o : Order T) (s : T.Source) {V : Type} [Fintype V]
    (R : V → V → Prop) (ht : Tournament R)
    (room : Fintype.card ((o.padding s).flat s).Node+((o.padding s).flat s).tips.card ≤ Fintype.card V+1) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  let P := o.padding s
  obtain ⟨f,forward,backward⟩ := (P.flat s).embed_packets P.Inner (o.permutable s)
    (P.siblings s) R ht room
  refine ⟨Function.Embedding.inl.trans f,?_⟩
  intro u v arc
  rcases arc with ⟨nr,par,up⟩|back
  · exact forward _ _ ⟨fun eq => nr (Sum.inl.inj eq),
      congrArg Sum.inl ((congrArg T.par (T.head_up up)).trans par)⟩
  · exact backward (.inl u) (.inl v) back

theorem at_sumner (o : Order T) (s : T.Source) (n2 : 2 ≤ Fintype.card T.X)
    (budget : 2*o.total s+1 ≤ T.supports.card) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (room : 2*Fintype.card T.X-2 ≤ Fintype.card V) :
    ∃ f : T.X ↪ V, ∀ u v, T.Arc u v → R (f u) (f v) := by
  apply o.embed_original s R ht
  apply le_trans (((o.padding s).fits_sumner_iff s n2).mpr _)
  · omega
  · rwa [o.extra_count s]

end Order
end SignedTree

theorem Rooting.shared_parents_on {W V : Type} [Fintype W] [Fintype V] {D : W → W → Prop}
    (a : Rooting D) (source : ∀ y, ¬D y a.root) (o : a.signed.Order) (n2 : 2 ≤ Fintype.card W)
    (budget : 2*o.total (a.signed_source source)+1 ≤ a.signed.supports.card)
    (R : V → V → Prop) (ht : Tournament R) (room : 2*Fintype.card W-2 ≤ Fintype.card V) :
    ∃ f : W ↪ V, ∀ u v, D u v → R (f u) (f v) := by
  obtain ⟨f,arcs⟩ := o.at_sumner (a.signed_source source) n2 budget R ht room
  exact ⟨f,fun u v uv => arcs u v ((a.arcs_iff _ _).mpr uv)⟩

end SumnerLocal.ThreeArmBounds

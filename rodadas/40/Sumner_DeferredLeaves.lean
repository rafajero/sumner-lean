import Sumner_InputTree
import Sumner_Pivot

namespace SumnerLocal.ThreeArmBounds.Deferred
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- Every vertex has at least k neighbors in each of the two directions. -/
def Semidegree {V : Type} [Fintype V] (R : V → V → Prop) (k : ℕ) :=
  ∀ v, k ≤ (nb (rev R) v).card ∧ k ≤ (nb R v).card

private theorem directed_degree {V : Type} [Fintype V] {R : V → V → Prop} {k : ℕ}
    (h : Semidegree R k) (v : V) (b : Bool) : k ≤ (nb (orient R b) v).card := by
  cases b
  · exact (h v).1
  · exact (h v).2

/-- The occupied pivot itself never consumes a slot in its own neighborhood. -/
private theorem free_count {V : Type} [Fintype V] {R : V → V → Prop}
    (ht : Tournament R) (v : V) (used : Finset V) (hv : v∈used) :
    (nb R v).card-(used.card-1) ≤ (nb R v \ used).card := by
  classical
  have no : v∉nb R v := fun h => ((ht _ _).mp ((mem_nb R _ _).mp h)).1 rfl
  have eq : nb R v \ used = nb R v \ used.erase v := by
    ext t
    by_cases same : t=v
    · subst t; simp [no]
    · simp [same]
  rw [eq,← card_erase_of_mem hv]
  exact le_card_sdiff _ _

/-- Greedy embedding of a parent-closed subset from a prescribed root image. -/
theorem grow_on (T : SignedTree) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (w : V) (S : Finset T.X) (root : T.root∈S)
    (closed : ∀ i∈S, T.par i∈S) (degree : Semidegree R (S.card-1)) :
    ∃ f : T.X → V, Set.InjOn f (↑S) ∧ f T.root=w ∧
      ∀ i∈S, i≠T.root → orient R (T.up i) (f (T.par i)) (f i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ex : (S.erase T.root).Nonempty
    · obtain ⟨x,xm,maximal⟩ := exists_max_image _ T.tree.serial ex
      obtain ⟨xr,xs⟩ := mem_erase.mp xm
      let A := S.erase x
      have ar : T.root∈A := mem_erase.mpr ⟨xr.symm,root⟩
      have parent (i) (hi : i∈A) : T.par i∈A := by
        obtain ⟨ix,is'⟩ := mem_erase.mp hi
        refine mem_erase.mpr ⟨?_,closed i is'⟩
        by_cases ir : i=T.root
        · subst i; exact fun e => xr (e.symm.trans T.tree.root_parent)
        · intro eq
          have earlier : T.tree.serial (T.par i)<T.tree.serial i := T.tree.prior i ir
          have upper := maximal i (mem_erase.mpr ⟨ir,is'⟩)
          rw [eq] at earlier
          omega
      have ca : A.card=S.card-1 := card_erase_of_mem xs
      have subdeg : Semidegree R (A.card-1) := fun v =>
        ⟨(by omega : A.card-1≤S.card-1).trans (degree v).1,
         (by omega : A.card-1≤S.card-1).trans (degree v).2⟩
      obtain ⟨f,inj,fw,edges⟩ := ih A (erase_ssubset xs) ar parent subdeg
      have px : T.par x∈A := mem_erase.mpr
        ⟨fun e => (T.tree.prior x xr).ne (congrArg T.tree.serial e),closed x xs⟩
      let used := A.image f
      have usedp : f (T.par x)∈used := mem_image_of_mem _ px
      have cu : used.card≤S.card-1 := (card_image_le).trans ca.le
      have hpool := directed_degree degree (f (T.par x)) (T.up x)
      have room := free_count (orient_law ht (T.up x)) (f (T.par x)) used usedp
      have nonempty := card_pos.mpr ⟨_,usedp⟩
      obtain ⟨y,hy⟩ := card_pos.mp (show 0<(nb (orient R (T.up x)) (f (T.par x)) \ used).card by omega)
      obtain ⟨ym,free⟩ := mem_sdiff.mp hy
      let g := fun i => if i=x then y else f i
      have same {i} (hi : i∈A) : g i=f i := if_neg (mem_erase.mp hi).1
      refine ⟨g,?_,(same ar).trans fw,?_⟩
      · intro i hi j hj eq
        by_cases ix : i=x <;> by_cases jx : j=x
        · exact ix.trans jx.symm
        · subst i
          have ja : j∈A := mem_erase.mpr ⟨jx,hj⟩
          exact False.elim (free (by rw [show y=f j from (by simpa [g,jx] using eq)]; exact mem_image_of_mem _ ja))
        · subst j
          have ia : i∈A := mem_erase.mpr ⟨ix,hi⟩
          exact False.elim (free (by rw [show y=f i from (by simpa [g,ix] using eq.symm)]; exact mem_image_of_mem _ ia))
        · exact inj (mem_erase.mpr ⟨ix,hi⟩) (mem_erase.mpr ⟨jx,hj⟩) (by simpa [g,ix,jx] using eq)
      · intro i hi nr
        by_cases ix : i=x
        · subst i; rw [same px,show g x=y from if_pos rfl]; exact (mem_nb _ _ _).mp ym
        · have ia : i∈A := mem_erase.mpr ⟨ix,hi⟩
          rw [same ia,same (parent i ia)]
          exact edges i ia nr
    · have only (i) (hi : i∈S) : i=T.root := by
        by_contra ne; exact ex ⟨i,mem_erase.mpr ⟨ne,hi⟩⟩
      exact ⟨fun _ => w,fun i hi j hj _ => (only i hi).trans (only j hj).symm,rfl,
        fun i hi nr => False.elim (nr (only i hi))⟩

/-- Embed the whole signed tree, keeping the common parent at w. The complement
of L is parent-closed and all vertices in L are children of the root in direction b. -/
theorem signed_at (T : SignedTree) (L : Finset T.X) (b : Bool)
    (nr : T.root∉L) (parents : ∀ i∈L, T.par i=T.root) (directions : ∀ i∈L, T.up i=b)
    (closed : ∀ i∉L, T.par i∉L) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (w : V) (large : Fintype.card T.X-1 ≤ (nb (orient R b) w).card)
    (degree : Semidegree R (Fintype.card T.X-L.card-1)) :
    ∃ f : T.X ↪ V, f T.root=w ∧ ∀ u v, T.Arc u v → R (f u) (f v) := by
  classical
  let S := Lᶜ
  have cr : T.root∈S := mem_compl.mpr nr
  have cs : S.card=Fintype.card T.X-L.card := card_compl _
  obtain ⟨g,inj,root,edges⟩ := grow_on T R ht w S cr
    (fun i h => mem_compl.mpr (closed i (mem_compl.mp h))) (cs ▸ degree)
  let used := S.image g
  have wu : w∈used := root ▸ mem_image_of_mem g cr
  have size : used.card ≤ Fintype.card T.X-L.card := card_image_le.trans cs.le
  have space := free_count (orient_law ht b) w used wu
  have lc := L.card_le_univ
  have uc := card_pos.mpr ⟨_,wu⟩
  let available := nb (orient R b) w \ used
  have enough : L.card≤available.card := by dsimp [available]; omega
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↑L : Type) ≤ Fintype.card (↑available : Type) by simpa using enough)
  let f (i : T.X) := if e : i∈L then (h ⟨i,e⟩).val else g i
  have inside {i} (hi : i∈L) : f i=(h ⟨i,hi⟩).val := dif_pos hi
  have outside {i} (hi : i∉L) : f i=g i := dif_neg hi
  have free {i} (hi : i∈L) : f i∉used := by rw [inside hi]; exact (mem_sdiff.mp (h ⟨i,hi⟩).property).2
  have occupied {i} (hi : i∉L) : f i∈used := by rw [outside hi]; exact mem_image_of_mem _ (mem_compl.mpr hi)
  have inject : Function.Injective f := by
    intro i j eq
    by_cases li : i∈L <;> by_cases lj : j∈L
    · rw [inside li,inside lj] at eq
      exact congrArg Subtype.val (h.injective (Subtype.ext eq))
    · exact False.elim (free li (eq.symm ▸ occupied lj))
    · exact False.elim (free lj (eq ▸ occupied li))
    · exact inj (mem_compl.mpr li) (mem_compl.mpr lj) ((outside li).symm.trans (eq.trans (outside lj)))
  have fw : f T.root=w := (outside nr).trans root
  have step (i) (ir : i≠T.root) : orient R (T.up i) (f (T.par i)) (f i) := by
    by_cases hi : i∈L
    · rw [directions i hi,parents i hi,fw,inside hi]
      exact (mem_nb _ _ _).mp (mem_sdiff.mp (h ⟨i,hi⟩).property).1
    · rw [outside hi,outside (closed i hi)]
      exact edges _ (mem_compl.mpr hi) ir
  refine ⟨⟨f,inject⟩,fw,?_⟩
  rintro u v (⟨nr',p,d⟩|⟨nr',p,d⟩)
  · simpa only [p,d,orient,if_true,Bool.true_eq] using step v nr'
  · simpa only [p,d,orient,Bool.false_eq_true,if_false] using step u nr'

/-- Input-tree form of the deferred-leaf lemma at Sumner's order. -/
theorem leaves {X V : Type} [Fintype X] [Fintype V] {D : X → X → Prop}
    (t : Rooting D) (L : Finset X) (b : Bool) (nr : t.root∉L)
    (parents : ∀ i∈L, t.parent i=t.root)
    (directions : ∀ i∈L, orient D b t.root i) (closed : ∀ i∉L, t.parent i∉L)
    (n2 : 2≤Fintype.card X) (R : V → V → Prop) (ht : Tournament R)
    (room : 2*Fintype.card X-2 ≤ Fintype.card V)
    (degree : Semidegree R (Fintype.card X-L.card-1)) : Embeds D R := by
  classical
  obtain ⟨w,_,_,hw⟩ := Attachment.degrees_on (orient R b) (orient_law ht b) univ 0
    (Fintype.card X-1) (by rw [card_univ]; omega)
  have dir (i) (hi : i∈L) : t.signed.up i=b := by
    change decide (D (t.parent i) i)=b
    rw [parents i hi]
    cases b
    · exact decide_eq_false (t.asymmetric i t.root (directions i hi))
    · exact decide_eq_true (directions i hi)
  obtain ⟨f,_,edges⟩ := signed_at t.signed L b nr parents dir closed R ht w hw degree
  exact ⟨f,fun u v h => edges _ _ ((t.arcs_iff u v).mpr h)⟩

/-- Combine a semidegree proof and two unconditional one-sided pivot rules. -/
theorem extremes {X : Type} {D : X → X → Prop} (M k : ℕ) (sink source : Pivot.Rule D)
    (si : sink.incoming≤M-k) (so : sink.outgoing=0)
    (ti : source.incoming=0) (to' : source.outgoing≤M-k)
    (balanced : ∀ (R : Fin M → Fin M → Prop), Tournament R → Semidegree R k → Embeds D R) :
    Universal D M := by
  apply Pivot.of_exact
  intro R ht
  by_cases ok : Semidegree R k
  · exact balanced R ht ok
  classical
  unfold Semidegree at ok
  push_neg at ok
  obtain ⟨v,h⟩ := ok
  have total := RootDegrees.degree_total R ht v
  rw [Fintype.card_fin] at total
  by_cases low : k≤(nb (rev R) v).card
  · have h' := h low
    exact sink.realize R ht v (by omega) (by rw [so]; exact Nat.zero_le _)
  · exact source.realize R ht v (by rw [ti]; exact Nat.zero_le _) (by omega)

end SumnerLocal.ThreeArmBounds.Deferred

import Sumner_TwoLeafPools

namespace SumnerLocal.ThreeArmBounds.TwoParents
open Finset MixedBrooms SinkExtension Attachment.Graft
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed
open scoped Classical

/-- Grow from any nonempty parent-closed seed and keep each prescribed image. -/
theorem grow_from (T : SignedTree) {V : Type} [Fintype V] (R : V → V → Prop)
    (ht : Tournament R) (K : Finset T.X) (root : T.root∈K)
    (kc : ∀ i∈K,T.par i∈K) (f₀ : T.X → V) (inj₀ : Set.InjOn f₀ (↑K))
    (step₀ : ∀ i∈K,i≠T.root → orient R (T.up i) (f₀ (T.par i)) (f₀ i))
    (degree : Deferred.Semidegree R (Fintype.card T.X-1)) :
    ∃ f : T.X ↪ V, (∀ i∈K,f i=f₀ i) ∧ ∀ i j,T.Arc i j → R (f i) (f j) := by
  classical
  have extendS (S : Finset T.X) (base : K⊆S) (closed : ∀ i∈S,T.par i∈S) :
      ∃ f : T.X → V, Set.InjOn f (↑S) ∧ (∀ i∈K,f i=f₀ i) ∧
        ∀ i∈S,i≠T.root → orient R (T.up i) (f (T.par i)) (f i) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases ex : (S\K).Nonempty
      · obtain ⟨x,hx,top⟩ := exists_max_image _ T.tree.serial ex
        obtain ⟨xs,xk⟩ := mem_sdiff.mp hx
        have nr : x≠T.root := fun eq => xk (eq ▸ root)
        let A := S.erase x
        have ka : K⊆A := fun i hi => mem_erase.mpr ⟨fun eq => xk (eq ▸ hi),base hi⟩
        have ac (i) (hi : i∈A) : T.par i∈A := by
          obtain ⟨_,is'⟩ := mem_erase.mp hi
          refine mem_erase.mpr ⟨?_,closed i is'⟩
          intro eq
          by_cases ik : i∈K
          · exact xk (eq ▸ kc i ik)
          have less : T.tree.serial (T.par i)<T.tree.serial i := T.tree.prior i (fun e => ik (e ▸ root))
          rw [eq] at less
          exact (top i (mem_sdiff.mpr ⟨is',ik⟩)).not_lt less
        obtain ⟨f,inj,agree,edges⟩ := ih A (erase_ssubset xs) ka ac
        have px : T.par x∈A := mem_erase.mpr ⟨fun e => (T.tree.prior x nr).ne (congrArg T.tree.serial e),closed x xs⟩
        let used := A.image f
        let z := f (T.par x)
        let N := nb (orient R (T.up x)) z
        have usedZ : z∈used := mem_image_of_mem _ px
        have outside : z∉N := fun h => ((orient_law ht (T.up x) _ _).mp ((mem_nb _ _ _).mp h)).1 rfl
        have large : Fintype.card T.X-1≤N.card := by
          cases h : T.up x <;> simp only [N,h] <;> first | exact (degree z).1 | exact (degree z).2
        have size : used.card≤S.card-1 := card_image_le.trans (card_erase_of_mem xs).le
        have maxS := S.card_le_univ
        have reduced := le_card_sdiff (used.erase z) N
        rw [card_erase_of_mem usedZ] at reduced
        have pos := card_pos.mpr ⟨_,usedZ⟩
        obtain ⟨w,hw⟩ := card_pos.mp (show 0<(N\used.erase z).card by omega)
        obtain ⟨wm,unused⟩ := mem_sdiff.mp hw
        have fresh : w∉used := fun h => unused (mem_erase.mpr ⟨fun e => outside (e ▸ wm),h⟩)
        let g (i : T.X) := if i=x then w else f i
        have same {i} (m : i∈A) : g i=f i := if_neg (mem_erase.mp m).1
        have gx : g x=w := if_pos rfl
        refine ⟨g,?_,fun i hi => (same (ka hi)).trans (agree i hi),?_⟩
        · intro i hi j hj eq
          by_cases ix : i=x <;> by_cases jx : j=x
          · exact ix.trans jx.symm
          · subst i; rw [gx,same (mem_erase.mpr ⟨jx,hj⟩)] at eq
            exact False.elim (fresh (eq ▸ mem_image_of_mem f (mem_erase.mpr ⟨jx,hj⟩)))
          · subst j; rw [gx,same (mem_erase.mpr ⟨ix,hi⟩)] at eq
            exact False.elim (fresh (eq ▸ mem_image_of_mem f (mem_erase.mpr ⟨ix,hi⟩)))
          · have ia : i∈A := mem_erase.mpr ⟨ix,hi⟩
            have ja : j∈A := mem_erase.mpr ⟨jx,hj⟩
            rw [same ia,same ja] at eq; exact inj ia ja eq
        · intro i hi ir
          by_cases ix : i=x
          · subst i; rw [same px,gx]; exact (mem_nb _ _ _).mp wm
          · have ia : i∈A := mem_erase.mpr ⟨ix,hi⟩
            rw [same ia,same (ac i ia)]; exact edges i ia ir
      · have same : S=K := Subset.antisymm (fun i hi => by
          by_contra miss; exact ex ⟨i,mem_sdiff.mpr ⟨hi,miss⟩⟩) base
        subst S; exact ⟨f₀,inj₀,fun _ _ => rfl,step₀⟩
  obtain ⟨f,inj,agree,edges⟩ := extendS univ (subset_univ _) (fun _ _ => mem_univ _)
  let g : T.X ↪ V := ⟨f,fun _ _ h => inj (mem_univ _) (mem_univ _) h⟩
  refine ⟨g,agree,?_⟩
  rintro i j (⟨nr,p,d⟩|⟨nr,p,d⟩)
  · simpa only [p,d,orient,if_true,Bool.true_eq] using edges j (mem_univ _) nr
  · simpa only [p,d,orient,if_false,Bool.false_eq_true] using edges i (mem_univ _) nr

end SumnerLocal.ThreeArmBounds.TwoParents

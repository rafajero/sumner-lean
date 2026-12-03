import Sumner_TailScaffold
import Sumner_DirectedGrowth

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail
open Finset Graft

/-- Complete the four off-path roles while leaving the chosen continuation
unused. The two interchangeable base leaves save two places in the degree count. -/
private theorem reserved {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (e : Fin 7 ↪ V) (L : List V) (sk : Skeleton R e) (yp : R (e 1) (e 0))
    (apart : ∀ i, e i ∉ L) (many : L.length+10 ≤ (nb R (e 0)).card) :
    ∃ f : arm.Nodes ↪ V, f arm.root = e 5 ∧ (∀ i j, arm.arc i j → R (f i) (f j)) ∧
      ∀ i, f i ∉ L := by
  classical
  let B := nb R (e 0)
  let U := univ.image e
  let D := (B \ U) \ L.toFinset
  have sub : B ∩ U ⊆ ((univ.erase (0 : Fin 7)).erase 1).image e := by
    intro z hz; obtain ⟨zb,zu⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp zu
    have pi := (mem_nb R (e 0) (e i)).mp zb
    refine mem_image.mpr ⟨i,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,rfl⟩
    · rintro rfl; exact ((ht _ _).mp yp).2 pi
    · rintro rfl; exact ((ht _ _).mp pi).1 rfl
  have cap : (B ∩ U).card ≤ 5 :=
    (card_le_card sub).trans (card_image_le.trans_eq (by decide))
  have enough : 5 ≤ D.card := by
    have := card_sdiff_add_card_inter B U
    have := card_sdiff_add_card_inter (B \ U) L.toFinset
    have := (card_le_card (inter_subset_right (B \ U) L.toFinset)).trans L.toFinset_card_le
    change L.length+10 ≤ B.card at many
    change 5 ≤ ((B \ U) \ L.toFinset).card; omega
  obtain ⟨c,hc,h₁,h₂⟩ := degrees_on R ht D 2 1 (by omega)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h₁
  obtain ⟨z,hz⟩ := card_pos.mp h₂
  obtain ⟨ad,ac⟩ := mem_filter.mp ha
  obtain ⟨bd,bc⟩ := mem_filter.mp hb
  obtain ⟨zd,cz⟩ := mem_filter.mp hz
  have az : a ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ ac)
  have bz : b ≠ z := fun eq => ((ht _ _).mp cz).2 (eq ▸ bc)
  let q : Fin 4 ↪ V := ⟨[c,a,b,z].get,List.nodup_iff_injective_get.mp (by
    simp [List.nodup_cons,((ht _ _).mp ac).1.symm,((ht _ _).mp bc).1.symm,((ht _ _).mp cz).1,ab,az,bz])⟩
  have qd (i : Fin 4) : q i ∈ D := by
    have h : q i ∈ [c,a,b,z] := List.get_mem _ _ _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with he|he|he|he <;> rw [he] <;> assumption
  let f := combine e q (by
    intro i j eq; apply (mem_sdiff.mp (mem_sdiff.mp (qd j)).1).2
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩)
  have pc : R (e 0) c := (mem_nb _ _ _).mp (mem_sdiff.mp (mem_sdiff.mp hc).1).1
  obtain ⟨pg,yg,gu,ub,bt,xb⟩ := sk
  refine ⟨f,rfl,?_,?_⟩
  · intro i j edge
    simp only [arm,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
    rcases edge with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
      first | exact pg | exact yg | exact gu | exact ub | exact bt | exact xb |
              exact pc | exact ac | exact bc | exact cz
  · intro i; cases i with
    | inl i => exact apart i
    | inr i => exact fun hi => (mem_sdiff.mp (qd i)).2 (List.mem_toFinset.mpr hi)

/-- Each new vertex on the directed segment costs just one candidate for the
root, uniformly in its length. -/
theorem marked_tail (r : ℕ) : Guaranteed (Copy (grow arm r)) (r+7) (2*r+16) := by
  induction r with
  | zero => exact marked_arm
  | succ r ih =>
    classical
    intro V _ R ht M hm room
    by_cases big : ∃ v ∈ M, r+7 ≤ (nb (rev R) v).card
    · obtain ⟨v,vm,deg⟩ := big
      exact ⟨v,vm,high ih R ht v deg (by omega)⟩
    · obtain ⟨e,L,sk,yp,len,nd,inside,tailM,path⟩ := Median.scaffold R ht M (r+1) hm
      have small : (nb (rev R) (e 0)).card < r+7 :=
        Nat.lt_of_not_ge (fun h => big ⟨e 0,(inside 0).1,h⟩)
      have part : (nb R (e 0))ᶜ = insert (e 0) (nb (rev R) (e 0)) := by
        ext v; simp only [mem_compl,mem_insert,mem_nb]
        by_cases eq : v=e 0
        · subst v; simp [show ¬ R (e 0) (e 0) from fun h => ((ht _ _).mp h).1 rfl]
        · simp [eq,rev,ht v (e 0)]
      have no : e 0 ∉ nb (rev R) (e 0) := fun h => ((ht _ _).mp ((mem_nb (rev R) _ _).mp h)).1 rfl
      have hc := congrArg Finset.card part
      rw [card_compl,card_insert_of_not_mem no] at hc
      obtain ⟨f,root,arcs,free⟩ := reserved R ht e L sk yp (fun i => (inside i).2) (by omega)
      obtain ⟨w,wm,copy⟩ := follow R L arm f arcs nd free (root ▸ path)
      rw [len] at copy; rw [root] at wm
      exact ⟨w,(List.mem_cons.mp wm).elim (fun eq => eq ▸ (inside 5).1) (tailM _),copy⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Tail

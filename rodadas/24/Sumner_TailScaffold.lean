import Sumner_AnchoredSeven

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median
open Finset

/-- Embed the seven-role base and an arbitrarily long directed continuation,
using exactly 7+r prescribed vertices. The two predecessors of g are
interchangeable and are named so that y points to p. -/
theorem scaffold {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (M : Finset V) (r : ℕ) (room : r+7 ≤ M.card) :
    ∃ (e : Fin 7 ↪ V) (L : List V), Skeleton R e ∧ R (e 1) (e 0) ∧
      L.length = r ∧ L.Nodup ∧ (∀ i, e i ∈ M ∧ e i ∉ L) ∧
      (∀ x ∈ L, x ∈ M) ∧ List.Chain R (e 5) L := by
  classical
  obtain ⟨A,sub,sz⟩ := le_card_iff_exists_subset_card.mp room
  obtain ⟨K,perm,best⟩ := best_exists R A.toList
  have len : K.length = r+7 := by simpa [sz] using perm.length_eq
  have nd := perm.nodup_iff.mpr A.nodup_toList
  have inside (x) (hx : x ∈ K) : x ∈ M := sub (by simpa using perm.mem_iff.mp hx)
  rcases K with _|⟨a,K⟩
  · simp at len
  rcases K with _|⟨b,K⟩
  · simp at len
  rcases K with _|⟨c,K⟩
  · simp at len
  rcases K with _|⟨d,K⟩
  · simp at len
  rcases K with _|⟨e,K⟩
  · simp at len
  rcases K with _|⟨f,K⟩
  · simp at len
  rcases K with _|⟨g,K⟩
  · simp at len

  let P := [a,b,c,d,e,f,g]
  change (P++K).Nodup at nd
  have parts := List.nodup_append.mp nd
  let l : Fin 7 ↪ V := ⟨P.get,List.nodup_iff_injective_get.mp parts.1⟩
  have initial := best_prefix P K best
  have along := chain ht P parts.1 initial
  have path (i : Fin 6) : R (l i.castSucc) (l i.succ) := (List.chain'_iff_get.mp along) i.val i.isLt
  obtain ⟨v,tip,sk⟩ := last_seven R ht l path (by exact initial)
  have ch := chain ht (P++K) nd best
  have trail : List.Chain R g K := ch.tail.tail.tail.tail.tail.tail
  let h := v.trans l
  have htip : h 5 = g := by change l (v 5) = g; rw [tip]; rfl
  obtain ⟨pg,yg,gu,ub,bt,xb⟩ := sk
  have inMarks (i : Fin 7) : h i ∈ M ∧ h i ∉ K := by
    have mem : h i ∈ P := List.get_mem _ _ _
    exact ⟨inside _ (List.mem_append_left _ mem),fun hk => parts.2.2 mem hk⟩
  have allK (x) (hx : x ∈ K) := inside x (List.mem_append_right P hx)
  have count : K.length = r := by simp at len; omega
  by_cases yp : R (h 1) (h 0)
  · exact ⟨h,K,⟨pg,yg,gu,ub,bt,xb⟩,yp,count,parts.2.1,inMarks,allK,htip ▸ trail⟩
  · let swap : Fin 7 ↪ Fin 7 := ⟨[1,0,2,3,4,5,6].get,by decide⟩
    refine ⟨swap.trans h,K,⟨yg,pg,gu,ub,bt,xb⟩,?_,count,parts.2.1,fun i => inMarks (swap i),allK,?_⟩
    · exact (ht _ _).mpr ⟨fun eq => (by decide : (0 : Fin 7) ≠ 1) (h.injective eq),yp⟩
    · change List.Chain R (h 5) K; rw [htip]; exact trail

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median

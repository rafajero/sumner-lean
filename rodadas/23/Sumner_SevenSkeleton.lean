import Sumner_MixedBend

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite
open Finset Graft

/-- Schematic labels p,y,g,u₁,u₂,u₃,x; the last leaf points to u₂. -/
def Skeleton {V : Type} (R : V → V → Prop) (e : Fin 7 → V) : Prop :=
  R (e 0) (e 2) ∧ R (e 1) (e 2) ∧ R (e 2) (e 3) ∧
  R (e 3) (e 4) ∧ R (e 4) (e 5) ∧ R (e 6) (e 4)

/-- Directed path on k+2 distinct marked vertices. -/
theorem path_on_marks {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (M : Finset V) (k : ℕ) (hm : k+2 ≤ M.card) :
    ∃ e : Fin (k+2) ↪ V, (∀ i, e i ∈ M) ∧ ∀ i : Fin (k+1), R (e i.castSucc) (e i.succ) := by
  obtain ⟨g,L,P,len,nd,chain,inside,cp,cand⟩ :=
    PathFan.path_fan (orient R false) (orient_law ht false) M k 1 (by decide) hm
  subst k
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨pm,free,pg⟩ := cand p hp
  have no := List.nodup_cons.mpr ⟨free,nd⟩
  let e : Fin (L.length+2) ↪ V := ⟨(p::g::L).get,List.nodup_iff_injective_get.mp no⟩
  refine ⟨e,?_,?_⟩
  · intro i
    have hx : e i ∈ p::g::L := List.get_mem _ _ _
    exact (List.mem_cons.mp hx).elim (fun eq => eq ▸ pm) (inside _)
  · have ch : List.Chain' R (p::g::L) := List.Chain.cons pg chain
    intro i
    exact (List.chain'_iff_get.mp ch) i.val (by simp)

/-- Finite orientation certificate after ordering seven marks along a directed path.
At each split either orientation of one chord supplies the indicated permutation. -/
theorem ordered_seven (E : Fin 7 → Fin 7 → Prop) (law : Tournament E)
    (chain : ∀ i : Fin 6, E i.castSucc i.succ) : ∃ f : Fin 7 ↪ Fin 7, Skeleton E f := by
  by_cases h03 : E 0 3
  · by_cases h16 : E 1 6
    · by_cases h24 : E 2 4
      · by_cases h15 : E 1 5
        · exact ⟨⟨[0,2,3,4,5,6,1].get,by decide⟩,h03,chain 2,chain 3,chain 4,chain 5,h15⟩
        · have h51 := (law 5 1).mpr ⟨by decide,h15⟩
          exact ⟨⟨[2,3,4,5,1,6,0].get,by decide⟩,h24,chain 3,chain 4,h51,h16,chain 0⟩
      · have h42 := (law 4 2).mpr ⟨by decide,h24⟩
        by_cases h13 : E 1 3
        · by_cases h25 : E 2 5
          · exact ⟨⟨[0,1,3,4,5,6,2].get,by decide⟩,h03,h13,chain 3,chain 4,chain 5,h25⟩
          · have h52 := (law 5 2).mpr ⟨by decide,h25⟩
            by_cases h26 : E 2 6
            · exact ⟨⟨[0,1,3,4,2,6,5].get,by decide⟩,h03,h13,chain 3,h42,h26,h52⟩
            · have h62 := (law 6 2).mpr ⟨by decide,h26⟩
              exact ⟨⟨[1,5,6,2,3,4,0].get,by decide⟩,h16,chain 5,h62,chain 2,chain 3,h03⟩
        · have h31 := (law 3 1).mpr ⟨by decide,h13⟩
          by_cases h25 : E 2 5
          · exact ⟨⟨[0,3,1,2,5,6,4].get,by decide⟩,chain 0,h31,chain 1,h25,chain 5,chain 4⟩
          · have h52 := (law 5 2).mpr ⟨by decide,h25⟩
            exact ⟨⟨[4,5,2,3,1,6,0].get,by decide⟩,h42,h52,chain 2,h31,h16,chain 0⟩
    · have h61 := (law 6 1).mpr ⟨by decide,h16⟩
      by_cases h15 : E 1 5
      · exact ⟨⟨[0,2,3,4,5,6,1].get,by decide⟩,h03,chain 2,chain 3,chain 4,chain 5,h15⟩
      · have h51 := (law 5 1).mpr ⟨by decide,h15⟩
        exact ⟨⟨[5,6,1,2,3,4,0].get,by decide⟩,h51,h61,chain 1,chain 2,chain 3,h03⟩
  · have h30 := (law 3 0).mpr ⟨by decide,h03⟩
    by_cases h25 : E 2 5
    · by_cases h05 : E 0 5
      · by_cases h13 : E 1 3
        · exact ⟨⟨[1,2,3,4,5,6,0].get,by decide⟩,h13,chain 2,chain 3,chain 4,chain 5,h05⟩
        · have h31 := (law 3 1).mpr ⟨by decide,h13⟩
          exact ⟨⟨[0,3,1,2,5,6,4].get,by decide⟩,chain 0,h31,chain 1,h25,chain 5,chain 4⟩
      · have h50 := (law 5 0).mpr ⟨by decide,h05⟩
        by_cases h14 : E 1 4
        · by_cases h06 : E 0 6
          · by_cases h24 : E 2 4
            · exact ⟨⟨[1,2,4,5,0,6,3].get,by decide⟩,h14,h24,chain 4,h50,h06,h30⟩
            · have h42 := (law 4 2).mpr ⟨by decide,h24⟩
              exact ⟨⟨[1,4,2,5,0,6,3].get,by decide⟩,chain 1,h42,h25,h50,h06,h30⟩
          · have h60 := (law 6 0).mpr ⟨by decide,h06⟩
            exact ⟨⟨[2,4,5,6,0,1,3].get,by decide⟩,h25,chain 4,chain 5,h60,chain 0,h30⟩
        · have h41 := (law 4 1).mpr ⟨by decide,h14⟩
          by_cases h35 : E 3 5
          · exact ⟨⟨[0,4,1,2,5,6,3].get,by decide⟩,chain 0,h41,chain 1,h25,chain 5,h35⟩
          · have h53 := (law 5 3).mpr ⟨by decide,h35⟩
            by_cases h16 : E 1 6
            · exact ⟨⟨[2,5,3,4,1,6,0].get,by decide⟩,chain 2,h53,chain 3,h41,h16,chain 0⟩
            · have h61 := (law 6 1).mpr ⟨by decide,h16⟩
              exact ⟨⟨[4,6,1,2,3,0,5].get,by decide⟩,h41,h61,chain 1,chain 2,h30,h53⟩
    · have h52 := (law 5 2).mpr ⟨by decide,h25⟩
      by_cases h04 : E 0 4
      · by_cases h26 : E 2 6
        · exact ⟨⟨[0,3,4,5,2,6,1].get,by decide⟩,h04,chain 3,chain 4,h52,h26,chain 1⟩
        · have h62 := (law 6 2).mpr ⟨by decide,h26⟩
          exact ⟨⟨[1,6,2,3,4,5,0].get,by decide⟩,chain 1,h62,chain 2,chain 3,chain 4,h04⟩
      · have h40 := (law 4 0).mpr ⟨by decide,h04⟩
        by_cases h06 : E 0 6
        · exact ⟨⟨[1,5,2,3,0,6,4].get,by decide⟩,chain 1,h52,chain 2,h30,h06,h40⟩
        · have h60 := (law 6 0).mpr ⟨by decide,h06⟩
          exact ⟨⟨[4,6,0,1,2,3,5].get,by decide⟩,h40,h60,chain 0,chain 1,chain 2,h52⟩

/-- Reserve the seven marked positions and order the interchangeable predecessors of g. -/
theorem seven {V : Type} [Fintype V] (R : V → V → Prop) (ht : Tournament R)
    (M : Finset V) (hm : 7 ≤ M.card) :
    ∃ e : Fin 7 ↪ V, (∀ i, e i ∈ M) ∧ Skeleton R e ∧ R (e 1) (e 0) := by
  obtain ⟨l,inside,chain⟩ := path_on_marks R ht M 5 hm
  let E (i j : Fin 7) := R (l i) (l j)
  have law : Tournament E := by
    intro i j; change R (l i) (l j) ↔ _; rw [ht]
    exact and_congr_left (fun _ => not_congr l.injective.eq_iff)
  obtain ⟨f,cert⟩ := ordered_seven E law chain
  let e := f.trans l
  obtain ⟨pg,yg,gu,ub,bt,xb⟩ := cert
  by_cases yp : R (e 1) (e 0)
  · exact ⟨e,fun i => inside (f i),⟨pg,yg,gu,ub,bt,xb⟩,yp⟩
  · let swap : Fin 7 ↪ Fin 7 := ⟨[1,0,2,3,4,5,6].get,by decide⟩
    refine ⟨swap.trans e,fun i => inside (f (swap i)),⟨yg,pg,gu,ub,bt,xb⟩,?_⟩
    exact (ht _ _).mpr ⟨fun h => (by decide : (0 : Fin 7) ≠ 1) (e.injective h),yp⟩

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite

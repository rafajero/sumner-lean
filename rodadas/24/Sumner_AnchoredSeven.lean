import Sumner_MedianWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median
variable {V : Type}

set_option maxHeartbeats 2000000 in
/-- The seven-role skeleton has a spanning placement whose tip is the final
vertex of a median order. Each rejected orientation improves that order by
moving one vertex. No search runs during use of the lemma. -/
theorem last_seven (R : V → V → Prop) (ht : Tournament R) (l : Fin 7 ↪ V)
    (path : ∀ i : Fin 6, R (l i.castSucc) (l i.succ))
    (best : Best R ([0,1,2,3,4,5,6].map l)) :
    ∃ f : Fin 7 ↪ Fin 7, f 5 = 6 ∧ Skeleton R (f.trans l) := by
  classical
  have off (i j : Fin 7) (h : R (l i) (l j)) : back R (l i) (l j) = 0 := by
    simp [back,((ht _ _).mp h).2]
  have on_ (i j : Fin 7) (h : R (l i) (l j)) : back R (l j) (l i) = 1 := by
    simp [back,h]
  by_cases h25 : R (l 2) (l 5)
  · by_cases h13 : R (l 1) (l 3)
    · by_cases h03 : R (l 0) (l 3)
      · exact ⟨⟨[0,1,3,4,5,6,2].get,by decide⟩,rfl,h03,h13,path 3,path 4,path 5,h25⟩
      · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 7) ≠ 0) (l.injective eq),h03⟩
        by_cases h05 : R (l 0) (l 5)
        · exact ⟨⟨[1,2,3,4,5,6,0].get,by decide⟩,rfl,h13,path 2,path 3,path 4,path 5,h05⟩
        · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 0) (l.injective eq),h05⟩
          by_cases h02 : R (l 0) (l 2)
          · by_cases h35 : R (l 3) (l 5)
            · exact ⟨⟨[0,1,2,3,5,6,4].get,by decide⟩,rfl,h02,path 1,path 2,h35,path 5,path 4⟩
            · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 3) (l.injective eq),h35⟩
              by_cases h04 : R (l 0) (l 4)
              · by_cases h36 : R (l 3) (l 6)
                · by_cases h24 : R (l 2) (l 4)
                  · exact ⟨⟨[0,2,4,5,3,6,1].get,by decide⟩,rfl,h04,h24,path 4,h53,h36,h13⟩
                  · have h42 := (ht (l 4) (l 2)).mpr ⟨fun eq => (by decide : (4 : Fin 7) ≠ 2) (l.injective eq),h24⟩
                    exact ⟨⟨[0,4,2,5,3,6,1].get,by decide⟩,rfl,h02,h42,h25,h53,h36,h13⟩
                · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 7) ≠ 3) (l.injective eq),h36⟩
                  have improvement := best _ ((show ([0,1,2,4,5,6,3] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
                  simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                  omega
              · have h40 := (ht (l 4) (l 0)).mpr ⟨fun eq => (by decide : (4 : Fin 7) ≠ 0) (l.injective eq),h04⟩
                have improvement := best _ ((show ([1,2,3,4,5,0,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
                simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 0 2 (h02),on_ 0 2 (h02),off 3 0 (h30),on_ 3 0 (h30),off 4 0 (h40),on_ 4 0 (h40),off 5 0 (h50),on_ 5 0 (h50)] at improvement
                omega
          · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 7) ≠ 0) (l.injective eq),h02⟩
            have improvement := best _ ((show ([1,2,3,0,4,5,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
            omega
    · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 7) ≠ 1) (l.injective eq),h13⟩
      exact ⟨⟨[0,3,1,2,5,6,4].get,by decide⟩,rfl,path 0,h31,path 1,h25,path 5,path 4⟩
  · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 2) (l.injective eq),h25⟩
    by_cases h35 : R (l 3) (l 5)
    · by_cases h24 : R (l 2) (l 4)
      · by_cases h02 : R (l 0) (l 2)
        · exact ⟨⟨[0,1,2,3,5,6,4].get,by decide⟩,rfl,h02,path 1,path 2,h35,path 5,path 4⟩
        · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 7) ≠ 0) (l.injective eq),h02⟩
          by_cases h03 : R (l 0) (l 3)
          · by_cases h15 : R (l 1) (l 5)
            · exact ⟨⟨[0,2,3,4,5,6,1].get,by decide⟩,rfl,h03,path 2,path 3,path 4,path 5,h15⟩
            · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 1) (l.injective eq),h15⟩
              by_cases h05 : R (l 0) (l 5)
              · by_cases h46 : R (l 4) (l 6)
                · exact ⟨⟨[0,5,1,2,4,6,3].get,by decide⟩,rfl,path 0,h51,path 1,h24,h46,path 3⟩
                · have _h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 7) ≠ 4) (l.injective eq),h46⟩
                  by_cases h13 : R (l 1) (l 3)
                  · exact ⟨⟨[1,2,3,4,5,6,0].get,by decide⟩,rfl,h13,path 2,path 3,path 4,path 5,h05⟩
                  · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 7) ≠ 1) (l.injective eq),h13⟩
                    by_cases h14 : R (l 1) (l 4)
                    · by_cases h16 : R (l 1) (l 6)
                      · exact ⟨⟨[2,3,4,5,1,6,0].get,by decide⟩,rfl,h24,path 3,path 4,h51,h16,path 0⟩
                      · have h61 := (ht (l 6) (l 1)).mpr ⟨fun eq => (by decide : (6 : Fin 7) ≠ 1) (l.injective eq),h16⟩
                        have improvement := best _ ((show ([0,2,3,4,5,6,1] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
                        simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 1 2 (path 1),on_ 1 2 (path 1),off 3 1 (h31),on_ 3 1 (h31),off 1 4 (h14),on_ 1 4 (h14),off 5 1 (h51),on_ 5 1 (h51),off 6 1 (h61),on_ 6 1 (h61)] at improvement
                        omega
                    · have h41 := (ht (l 4) (l 1)).mpr ⟨fun eq => (by decide : (4 : Fin 7) ≠ 1) (l.injective eq),h14⟩
                      have improvement := best _ ((show ([0,2,3,4,1,5,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
                      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 1 2 (path 1),on_ 1 2 (path 1),off 3 1 (h31),on_ 3 1 (h31),off 4 1 (h41),on_ 4 1 (h41)] at improvement
                      omega
              · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 0) (l.injective eq),h05⟩
                have improvement := best _ ((show ([5,0,1,2,3,4,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
                simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 0 (h50),on_ 5 0 (h50),off 5 1 (h51),on_ 5 1 (h51),off 5 2 (h52),on_ 5 2 (h52),off 3 5 (h35),on_ 3 5 (h35),off 4 5 (path 4),on_ 4 5 (path 4)] at improvement
                omega
          · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 7) ≠ 0) (l.injective eq),h03⟩
            have improvement := best _ ((show ([1,2,3,0,4,5,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
            omega
      · have h42 := (ht (l 4) (l 2)).mpr ⟨fun eq => (by decide : (4 : Fin 7) ≠ 2) (l.injective eq),h24⟩
        have improvement := best _ ((show ([0,1,3,4,5,2,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
        simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 2 3 (path 2),on_ 2 3 (path 2),off 4 2 (h42),on_ 4 2 (h42),off 5 2 (h52),on_ 5 2 (h52)] at improvement
        omega
    · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 7) ≠ 3) (l.injective eq),h35⟩
      have improvement := best _ ((show ([0,1,5,2,3,4,6] : List (Fin 7)).Perm [0,1,2,3,4,5,6] by decide).map l)
      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 2 (h52),on_ 5 2 (h52),off 5 3 (h53),on_ 5 3 (h53),off 4 5 (path 4),on_ 4 5 (path 4)] at improvement
      omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median

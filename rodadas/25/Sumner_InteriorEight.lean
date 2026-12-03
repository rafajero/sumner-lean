import Sumner_IntervalMoves

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Median
variable {V : Type}

/-- The two incoming leaves at g, the path through the second junction,
and the extra leaf entering its penultimate vertex. -/
def patternEight (R : V → V → Prop) (e : Fin 8 → V) : Prop :=
  R (e 0) (e 2) ∧ R (e 1) (e 2) ∧ R (e 2) (e 3) ∧ R (e 3) (e 4) ∧ R (e 4) (e 5) ∧ R (e 5) (e 6) ∧ R (e 7) (e 5)

set_option maxHeartbeats 5000000 in
/-- Place the tip at the last vertex of the indicated median order. -/
theorem localEight (R : V → V → Prop) (ht : Tournament R) (l : Fin 8 ↪ V)
    (path : ∀ i : Fin 7, R (l i.castSucc) (l i.succ))
    (stable : Stable R ([0,1,2,3,4,5,6,7].map l)) :
    ∃ f : Fin 8 ↪ Fin 8, f 6 = 7 ∧ patternEight R (f.trans l) := by
  classical
  have off (i j : Fin 8) (h : R (l i) (l j)) : back R (l i) (l j) = 0 := by
    simp [back,((ht _ _).mp h).2]
  have on_ (i j : Fin 8) (h : R (l i) (l j)) : back R (l j) (l i) = 1 := by
    simp [back,h]
  by_cases h46 : R (l 4) (l 6)
  · by_cases h13 : R (l 1) (l 3)
    · by_cases h06 : R (l 0) (l 6)
      · exact ⟨⟨[1,2,3,4,5,6,7,0].get,by decide⟩,rfl,h13,path 2,path 3,path 4,path 5,path 6,h06⟩
      · have h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 0) (l.injective eq),h06⟩
        by_cases h02 : R (l 0) (l 2)
        · exact ⟨⟨[0,1,2,3,4,6,7,5].get,by decide⟩,rfl,h02,path 1,path 2,path 3,h46,path 6,path 5⟩
        · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 8) ≠ 0) (l.injective eq),h02⟩
          by_cases h03 : R (l 0) (l 3)
          · by_cases h36 : R (l 3) (l 6)
            · by_cases h05 : R (l 0) (l 5)
              · by_cases h25 : R (l 2) (l 5)
                · by_cases h15 : R (l 1) (l 5)
                  · by_cases h57 : R (l 5) (l 7)
                    · exact ⟨⟨[3,4,6,0,1,5,7,2].get,by decide⟩,rfl,h36,h46,h60,path 0,h15,h57,h25⟩
                    · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 8) ≠ 5) (l.injective eq),h57⟩
                      by_cases h04 : R (l 0) (l 4)
                      · by_cases h47 : R (l 4) (l 7)
                        · exact ⟨⟨[1,2,5,6,0,4,7,3].get,by decide⟩,rfl,h15,h25,path 5,h60,h04,h47,path 3⟩
                        · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 8) ≠ 4) (l.injective eq),h47⟩
                          have improvement := (stable [l 0,l 1,l 2,l 3] [l 4,l 5,l 6] [] (l 7)).2 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 4 (h74),on_ 7 4 (h74),off 7 5 (h75),on_ 7 5 (h75),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                          omega
                      · have h40 := (ht (l 4) (l 0)).mpr ⟨fun eq => (by decide : (4 : Fin 8) ≠ 0) (l.injective eq),h04⟩
                        exact ⟨⟨[2,4,0,1,5,6,7,3].get,by decide⟩,rfl,h20,h40,path 0,h15,path 5,path 6,h36⟩
                  · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 1) (l.injective eq),h15⟩
                    exact ⟨⟨[0,5,1,2,3,6,7,4].get,by decide⟩,rfl,path 0,h51,path 1,path 2,h36,path 6,h46⟩
                · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 2) (l.injective eq),h25⟩
                  exact ⟨⟨[1,5,2,0,3,6,7,4].get,by decide⟩,rfl,path 1,h52,h20,h03,h36,path 6,h46⟩
              · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 0) (l.injective eq),h05⟩
                exact ⟨⟨[2,5,0,1,3,6,7,4].get,by decide⟩,rfl,h20,h50,path 0,h13,h36,path 6,h46⟩
            · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 3) (l.injective eq),h36⟩
              by_cases h37 : R (l 3) (l 7)
              · exact ⟨⟨[4,5,6,0,1,3,7,2].get,by decide⟩,rfl,h46,path 5,h60,path 0,h13,h37,path 2⟩
              · have _h73 := (ht (l 7) (l 3)).mpr ⟨fun eq => (by decide : (7 : Fin 8) ≠ 3) (l.injective eq),h37⟩
                by_cases h35 : R (l 3) (l 5)
                · by_cases h26 : R (l 2) (l 6)
                  · exact ⟨⟨[0,1,3,4,5,6,7,2].get,by decide⟩,rfl,h03,h13,path 3,path 4,path 5,path 6,h26⟩
                  · have h62 := (ht (l 6) (l 2)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 2) (l.injective eq),h26⟩
                    by_cases h16 : R (l 1) (l 6)
                    · exact ⟨⟨[0,2,3,4,5,6,7,1].get,by decide⟩,rfl,h03,path 2,path 3,path 4,path 5,path 6,h16⟩
                    · have h61 := (ht (l 6) (l 1)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 1) (l.injective eq),h16⟩
                      have improvement := (stable [l 0] [l 1,l 2,l 3,l 4,l 5] [l 7] (l 6)).2 rfl
                      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 1 (h61),on_ 6 1 (h61),off 6 2 (h62),on_ 6 2 (h62),off 6 3 (h63),on_ 6 3 (h63),off 4 6 (h46),on_ 4 6 (h46),off 5 6 (path 5),on_ 5 6 (path 5)] at improvement
                      omega
                · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 3) (l.injective eq),h35⟩
                  have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7] (l 3)).1 rfl
                  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                  omega
          · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 0) (l.injective eq),h03⟩
            have improvement := (stable [] [l 1,l 2,l 3] [l 4,l 5,l 6,l 7] (l 0)).1 rfl
            simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
            omega
    · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 1) (l.injective eq),h13⟩
      by_cases h03 : R (l 0) (l 3)
      · by_cases h14 : R (l 1) (l 4)
        · exact ⟨⟨[0,2,3,1,4,6,7,5].get,by decide⟩,rfl,h03,path 2,h31,h14,h46,path 6,path 5⟩
        · have h41 := (ht (l 4) (l 1)).mpr ⟨fun eq => (by decide : (4 : Fin 8) ≠ 1) (l.injective eq),h14⟩
          have improvement := (stable [l 0] [l 2,l 3,l 4] [l 5,l 6,l 7] (l 1)).1 rfl
          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 1 2 (path 1),on_ 1 2 (path 1),off 3 1 (h31),on_ 3 1 (h31),off 4 1 (h41),on_ 4 1 (h41)] at improvement
          omega
      · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 0) (l.injective eq),h03⟩
        have improvement := (stable [] [l 0,l 1,l 2] [l 4,l 5,l 6,l 7] (l 3)).2 rfl
        simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 0 (h30),on_ 3 0 (h30),off 3 1 (h31),on_ 3 1 (h31),off 2 3 (path 2),on_ 2 3 (path 2)] at improvement
        omega
  · have h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 4) (l.injective eq),h46⟩
    by_cases h36 : R (l 3) (l 6)
    · by_cases h14 : R (l 1) (l 4)
      · by_cases h47 : R (l 4) (l 7)
        · by_cases h25 : R (l 2) (l 5)
          · by_cases h02 : R (l 0) (l 2)
            · exact ⟨⟨[0,1,2,5,6,4,7,3].get,by decide⟩,rfl,h02,path 1,h25,path 5,h64,h47,path 3⟩
            · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 8) ≠ 0) (l.injective eq),h02⟩
              by_cases h05 : R (l 0) (l 5)
              · by_cases h24 : R (l 2) (l 4)
                · by_cases h35 : R (l 3) (l 5)
                  · by_cases h04 : R (l 0) (l 4)
                    · by_cases h26 : R (l 2) (l 6)
                      · by_cases h13 : R (l 1) (l 3)
                        · exact ⟨⟨[1,2,3,5,6,4,7,0].get,by decide⟩,rfl,h13,path 2,h35,path 5,h64,h47,h04⟩
                        · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 1) (l.injective eq),h13⟩
                          exact ⟨⟨[0,3,1,4,5,6,7,2].get,by decide⟩,rfl,path 0,h31,h14,path 4,path 5,path 6,h26⟩
                      · have h62 := (ht (l 6) (l 2)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 2) (l.injective eq),h26⟩
                        exact ⟨⟨[3,5,6,2,0,4,7,1].get,by decide⟩,rfl,h36,path 5,h62,h20,h04,h47,h14⟩
                    · have h40 := (ht (l 4) (l 0)).mpr ⟨fun eq => (by decide : (4 : Fin 8) ≠ 0) (l.injective eq),h04⟩
                      exact ⟨⟨[1,2,4,0,5,6,7,3].get,by decide⟩,rfl,h14,h24,h40,h05,path 5,path 6,h36⟩
                  · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 3) (l.injective eq),h35⟩
                    exact ⟨⟨[0,2,5,3,6,4,7,1].get,by decide⟩,rfl,h05,h25,h53,h36,h64,h47,h14⟩
                · have h42 := (ht (l 4) (l 2)).mpr ⟨fun eq => (by decide : (4 : Fin 8) ≠ 2) (l.injective eq),h24⟩
                  exact ⟨⟨[1,4,2,0,5,6,7,3].get,by decide⟩,rfl,path 1,h42,h20,h05,path 5,path 6,h36⟩
              · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 0) (l.injective eq),h05⟩
                by_cases h03 : R (l 0) (l 3)
                · exact ⟨⟨[2,5,0,3,6,4,7,1].get,by decide⟩,rfl,h20,h50,h03,h36,h64,h47,h14⟩
                · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 0) (l.injective eq),h03⟩
                  have improvement := (stable [] [l 1,l 2,l 3] [l 4,l 5,l 6,l 7] (l 0)).1 rfl
                  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
                  omega
          · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 8) ≠ 2) (l.injective eq),h25⟩
            by_cases h02 : R (l 0) (l 2)
            · exact ⟨⟨[0,5,2,3,6,4,7,1].get,by decide⟩,rfl,h02,h52,path 2,h36,h64,h47,h14⟩
            · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 8) ≠ 0) (l.injective eq),h02⟩
              by_cases h03 : R (l 0) (l 3)
              · exact ⟨⟨[1,5,2,0,3,4,7,6].get,by decide⟩,rfl,path 1,h52,h20,h03,path 3,h47,h64⟩
              · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 8) ≠ 0) (l.injective eq),h03⟩
                have improvement := (stable [] [l 1,l 2,l 3] [l 4,l 5,l 6,l 7] (l 0)).1 rfl
                simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
                omega
        · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 8) ≠ 4) (l.injective eq),h47⟩
          have improvement := (stable [l 0,l 1,l 2,l 3] [l 5,l 6,l 7] [] (l 4)).1 rfl
          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 4 5 (path 4),on_ 4 5 (path 4),off 6 4 (h64),on_ 6 4 (h64),off 7 4 (h74),on_ 7 4 (h74)] at improvement
          omega
      · have h41 := (ht (l 4) (l 1)).mpr ⟨fun eq => (by decide : (4 : Fin 8) ≠ 1) (l.injective eq),h14⟩
        exact ⟨⟨[0,4,1,2,3,6,7,5].get,by decide⟩,rfl,path 0,h41,path 1,path 2,h36,path 6,path 5⟩
    · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 8) ≠ 3) (l.injective eq),h36⟩
      have improvement := (stable [l 0,l 1,l 2] [l 3,l 4,l 5] [l 7] (l 6)).2 rfl
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 3 (h63),on_ 6 3 (h63),off 6 4 (h64),on_ 6 4 (h64),off 5 6 (path 5),on_ 5 6 (path 5)] at improvement
      omega

theorem lastEight (R : V → V → Prop) (ht : Tournament R) (l : Fin 8 ↪ V)
    (path : ∀ i : Fin 7, R (l i.castSucc) (l i.succ))
    (best : Best R ([0,1,2,3,4,5,6,7].map l)) :
    ∃ f : Fin 8 ↪ Fin 8, f 6 = 7 ∧ patternEight R (f.trans l) :=
  localEight R ht l path (stable_of_best best)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

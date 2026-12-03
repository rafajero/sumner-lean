import Sumner_IntervalMoves

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior
open Median
variable {V : Type}

/-- The two incoming leaves at g, the path through the second junction,
and the extra leaf entering its penultimate vertex. -/
def patternNine (R : V → V → Prop) (e : Fin 9 → V) : Prop :=
  R (e 0) (e 2) ∧ R (e 1) (e 2) ∧ R (e 2) (e 3) ∧ R (e 3) (e 4) ∧ R (e 4) (e 5) ∧ R (e 5) (e 6) ∧ R (e 6) (e 7) ∧ R (e 8) (e 6)

set_option maxHeartbeats 5000000 in
/-- Place the tip at the last vertex of the indicated median order. -/
theorem localNine (R : V → V → Prop) (ht : Tournament R) (l : Fin 9 ↪ V)
    (path : ∀ i : Fin 8, R (l i.castSucc) (l i.succ))
    (stable : Stable R ([0,1,2,3,4,5,6,7,8].map l)) :
    ∃ f : Fin 9 ↪ Fin 9, f 7 = 8 ∧ patternNine R (f.trans l) := by
  classical
  have off (i j : Fin 9) (h : R (l i) (l j)) : back R (l i) (l j) = 0 := by
    simp [back,((ht _ _).mp h).2]
  have on_ (i j : Fin 9) (h : R (l i) (l j)) : back R (l j) (l i) = 1 := by
    simp [back,h]
  by_cases h57 : R (l 5) (l 7)
  · by_cases h14 : R (l 1) (l 4)
    · by_cases h24 : R (l 2) (l 4)
      · by_cases h13 : R (l 1) (l 3)
        · by_cases h07 : R (l 0) (l 7)
          · exact ⟨⟨[1,2,3,4,5,6,7,8,0].get,by decide⟩,rfl,h13,path 2,path 3,path 4,path 5,path 6,path 7,h07⟩
          · have h70 := (ht (l 7) (l 0)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 0) (l.injective eq),h07⟩
            by_cases h04 : R (l 0) (l 4)
            · by_cases h03 : R (l 0) (l 3)
              · by_cases h27 : R (l 2) (l 7)
                · exact ⟨⟨[0,1,3,4,5,6,7,8,2].get,by decide⟩,rfl,h03,h13,path 3,path 4,path 5,path 6,path 7,h27⟩
                · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                  by_cases h48 : R (l 4) (l 8)
                  · exact ⟨⟨[5,6,7,0,1,2,4,8,3].get,by decide⟩,rfl,h57,path 6,h70,path 0,path 1,h24,h48,path 3⟩
                  · have _h84 := (ht (l 8) (l 4)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 4) (l.injective eq),h48⟩
                    by_cases h37 : R (l 3) (l 7)
                    · by_cases h25 : R (l 2) (l 5)
                      · by_cases h17 : R (l 1) (l 7)
                        · exact ⟨⟨[0,2,3,4,5,6,7,8,1].get,by decide⟩,rfl,h03,path 2,path 3,path 4,path 5,path 6,path 7,h17⟩
                        · have h71 := (ht (l 7) (l 1)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 1) (l.injective eq),h17⟩
                          by_cases h47 : R (l 4) (l 7)
                          · by_cases h05 : R (l 0) (l 5)
                            · by_cases h58 : R (l 5) (l 8)
                              · exact ⟨⟨[3,6,7,1,2,4,5,8,0].get,by decide⟩,rfl,h37,path 6,h71,path 1,h24,path 4,h58,h05⟩
                              · have h85 := (ht (l 8) (l 5)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 5) (l.injective eq),h58⟩
                                by_cases h02 : R (l 0) (l 2)
                                · exact ⟨⟨[0,1,2,4,5,6,7,8,3].get,by decide⟩,rfl,h02,path 1,h24,path 4,path 5,path 6,path 7,h37⟩
                                · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 9) ≠ 0) (l.injective eq),h02⟩
                                  by_cases h26 : R (l 2) (l 6)
                                  · by_cases h06 : R (l 0) (l 6)
                                    · by_cases h68 : R (l 6) (l 8)
                                      · exact ⟨⟨[3,4,7,1,2,5,6,8,0].get,by decide⟩,rfl,h37,h47,h71,path 1,h25,path 5,h68,h06⟩
                                      · have h86 := (ht (l 8) (l 6)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 6) (l.injective eq),h68⟩
                                        have improvement := (stable [l 0,l 1,l 2,l 3,l 4] [l 5,l 6,l 7] [] (l 8)).2 rfl
                                        simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 8 5 (h85),on_ 8 5 (h85),off 8 6 (h86),on_ 8 6 (h86),off 7 8 (path 7),on_ 7 8 (path 7)] at improvement
                                        omega
                                    · have h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 0) (l.injective eq),h06⟩
                                      exact ⟨⟨[2,6,0,1,4,5,7,8,3].get,by decide⟩,rfl,h20,h60,path 0,h14,path 4,h57,path 7,h37⟩
                                  · have h62 := (ht (l 6) (l 2)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 2) (l.injective eq),h26⟩
                                    exact ⟨⟨[1,6,2,0,4,5,7,8,3].get,by decide⟩,rfl,path 1,h62,h20,h04,path 4,h57,path 7,h37⟩
                            · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 0) (l.injective eq),h05⟩
                              exact ⟨⟨[2,4,5,0,1,3,7,8,6].get,by decide⟩,rfl,h25,path 4,h50,path 0,h13,h37,path 7,path 6⟩
                          · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 4) (l.injective eq),h47⟩
                            have improvement := (stable [] [l 0,l 1,l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                            simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 0 (h70),on_ 7 0 (h70),off 7 1 (h71),on_ 7 1 (h71),off 7 2 (h72),on_ 7 2 (h72),off 3 7 (h37),on_ 3 7 (h37),off 7 4 (h74),on_ 7 4 (h74),off 5 7 (h57),on_ 5 7 (h57),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                            omega
                      · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 2) (l.injective eq),h25⟩
                        exact ⟨⟨[0,1,4,5,2,3,7,8,6].get,by decide⟩,rfl,h04,h14,path 4,h52,path 2,h37,path 7,path 6⟩
                    · have h73 := (ht (l 7) (l 3)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 3) (l.injective eq),h37⟩
                      by_cases h38 : R (l 3) (l 8)
                      · exact ⟨⟨[1,2,4,5,6,7,3,8,0].get,by decide⟩,rfl,h14,h24,path 4,path 5,path 6,h73,h38,h03⟩
                      · have h83 := (ht (l 8) (l 3)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 3) (l.injective eq),h38⟩
                        by_cases h47 : R (l 4) (l 7)
                        · by_cases h02 : R (l 0) (l 2)
                          · exact ⟨⟨[0,1,2,3,4,5,7,8,6].get,by decide⟩,rfl,h02,path 1,path 2,path 3,path 4,h57,path 7,path 6⟩
                          · have _h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 9) ≠ 0) (l.injective eq),h02⟩
                            by_cases h36 : R (l 3) (l 6)
                            · by_cases h17 : R (l 1) (l 7)
                              · exact ⟨⟨[0,2,3,4,5,6,7,8,1].get,by decide⟩,rfl,h03,path 2,path 3,path 4,path 5,path 6,path 7,h17⟩
                              · have h71 := (ht (l 7) (l 1)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 1) (l.injective eq),h17⟩
                                have improvement := (stable [] [l 0,l 1,l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                                simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 0 (h70),on_ 7 0 (h70),off 7 1 (h71),on_ 7 1 (h71),off 7 2 (h72),on_ 7 2 (h72),off 7 3 (h73),on_ 7 3 (h73),off 4 7 (h47),on_ 4 7 (h47),off 5 7 (h57),on_ 5 7 (h57),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                                omega
                            · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 3) (l.injective eq),h36⟩
                              by_cases h35 : R (l 3) (l 5)
                              · have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6,l 7,l 8] [] (l 3)).1 rfl
                                simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 3 5 (h35),on_ 3 5 (h35),off 6 3 (h63),on_ 6 3 (h63),off 7 3 (h73),on_ 7 3 (h73),off 8 3 (h83),on_ 8 3 (h83)] at improvement
                                omega
                              · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
                                have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7,l 8] (l 3)).1 rfl
                                simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                                omega
                        · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 4) (l.injective eq),h47⟩
                          have improvement := (stable [l 0,l 1] [l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 2 (h72),on_ 7 2 (h72),off 7 3 (h73),on_ 7 3 (h73),off 7 4 (h74),on_ 7 4 (h74),off 5 7 (h57),on_ 5 7 (h57),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                          omega
              · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
                exact ⟨⟨[1,2,3,0,4,5,7,8,6].get,by decide⟩,rfl,h13,path 2,h30,h04,path 4,h57,path 7,path 6⟩
            · have h40 := (ht (l 4) (l 0)).mpr ⟨fun eq => (by decide : (4 : Fin 9) ≠ 0) (l.injective eq),h04⟩
              by_cases h05 : R (l 0) (l 5)
              · exact ⟨⟨[1,2,3,4,0,5,7,8,6].get,by decide⟩,rfl,h13,path 2,path 3,h40,h05,h57,path 7,path 6⟩
              · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 0) (l.injective eq),h05⟩
                by_cases h03 : R (l 0) (l 3)
                · by_cases h36 : R (l 3) (l 6)
                  · exact ⟨⟨[1,2,4,0,3,6,7,8,5].get,by decide⟩,rfl,h14,h24,h40,h03,h36,path 6,path 7,h57⟩
                  · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 3) (l.injective eq),h36⟩
                    by_cases h37 : R (l 3) (l 7)
                    · exact ⟨⟨[4,5,0,1,2,3,7,8,6].get,by decide⟩,rfl,h40,h50,path 0,path 1,path 2,h37,path 7,path 6⟩
                    · have h73 := (ht (l 7) (l 3)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 3) (l.injective eq),h37⟩
                      by_cases h38 : R (l 3) (l 8)
                      · exact ⟨⟨[1,2,4,5,7,0,3,8,6].get,by decide⟩,rfl,h14,h24,path 4,h57,h70,h03,h38,h63⟩
                      · have h83 := (ht (l 8) (l 3)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 3) (l.injective eq),h38⟩
                        by_cases h35 : R (l 3) (l 5)
                        · have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6,l 7,l 8] [] (l 3)).1 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 3 5 (h35),on_ 3 5 (h35),off 6 3 (h63),on_ 6 3 (h63),off 7 3 (h73),on_ 7 3 (h73),off 8 3 (h83),on_ 8 3 (h83)] at improvement
                          omega
                        · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
                          have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7,l 8] (l 3)).1 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                          omega
                · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
                  by_cases h47 : R (l 4) (l 7)
                  · exact ⟨⟨[3,5,0,1,2,4,7,8,6].get,by decide⟩,rfl,h30,h50,path 0,path 1,h24,h47,path 7,path 6⟩
                  · have _h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 4) (l.injective eq),h47⟩
                    by_cases h06 : R (l 0) (l 6)
                    · exact ⟨⟨[1,2,3,4,0,6,7,8,5].get,by decide⟩,rfl,h13,path 2,path 3,h40,h06,path 6,path 7,h57⟩
                    · have _h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 0) (l.injective eq),h06⟩
                      by_cases h08 : R (l 0) (l 8)
                      · exact ⟨⟨[1,2,4,5,6,7,0,8,3].get,by decide⟩,rfl,h14,h24,path 4,path 5,path 6,h70,h08,h30⟩
                      · have _h80 := (ht (l 8) (l 0)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 0) (l.injective eq),h08⟩
                        by_cases h02 : R (l 0) (l 2)
                        · have improvement := (stable [] [l 1,l 2,l 3,l 4,l 5] [l 6,l 7,l 8] (l 0)).1 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 0 2 (h02),on_ 0 2 (h02),off 3 0 (h30),on_ 3 0 (h30),off 4 0 (h40),on_ 4 0 (h40),off 5 0 (h50),on_ 5 0 (h50)] at improvement
                          omega
                        · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 9) ≠ 0) (l.injective eq),h02⟩
                          have improvement := (stable [] [l 1,l 2,l 3] [l 4,l 5,l 6,l 7,l 8] (l 0)).1 rfl
                          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (path 0),on_ 0 1 (path 0),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
                          omega
        · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 1) (l.injective eq),h13⟩
          exact ⟨⟨[0,3,1,2,4,5,7,8,6].get,by decide⟩,rfl,path 0,h31,path 1,h24,path 4,h57,path 7,path 6⟩
      · have h42 := (ht (l 4) (l 2)).mpr ⟨fun eq => (by decide : (4 : Fin 9) ≠ 2) (l.injective eq),h24⟩
        by_cases h25 : R (l 2) (l 5)
        · by_cases h13 : R (l 1) (l 3)
          · by_cases h03 : R (l 0) (l 3)
            · exact ⟨⟨[0,1,3,4,2,5,7,8,6].get,by decide⟩,rfl,h03,h13,path 3,h42,h25,h57,path 7,path 6⟩
            · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
              by_cases h04 : R (l 0) (l 4)
              · exact ⟨⟨[1,2,3,0,4,5,7,8,6].get,by decide⟩,rfl,h13,path 2,h30,h04,path 4,h57,path 7,path 6⟩
              · have h40 := (ht (l 4) (l 0)).mpr ⟨fun eq => (by decide : (4 : Fin 9) ≠ 0) (l.injective eq),h04⟩
                exact ⟨⟨[3,4,0,1,2,5,7,8,6].get,by decide⟩,rfl,h30,h40,path 0,path 1,h25,h57,path 7,path 6⟩
          · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 1) (l.injective eq),h13⟩
            exact ⟨⟨[0,3,1,4,2,5,7,8,6].get,by decide⟩,rfl,path 0,h31,h14,h42,h25,h57,path 7,path 6⟩
        · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 2) (l.injective eq),h25⟩
          have improvement := (stable [l 0,l 1] [l 3,l 4,l 5] [l 6,l 7,l 8] (l 2)).1 rfl
          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 2 3 (path 2),on_ 2 3 (path 2),off 4 2 (h42),on_ 4 2 (h42),off 5 2 (h52),on_ 5 2 (h52)] at improvement
          omega
    · have h41 := (ht (l 4) (l 1)).mpr ⟨fun eq => (by decide : (4 : Fin 9) ≠ 1) (l.injective eq),h14⟩
      by_cases h36 : R (l 3) (l 6)
      · exact ⟨⟨[0,4,1,2,3,6,7,8,5].get,by decide⟩,rfl,path 0,h41,path 1,path 2,h36,path 6,path 7,h57⟩
      · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 3) (l.injective eq),h36⟩
        by_cases h35 : R (l 3) (l 5)
        · exact ⟨⟨[0,4,1,2,3,5,7,8,6].get,by decide⟩,rfl,path 0,h41,path 1,path 2,h35,h57,path 7,path 6⟩
        · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
          have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7,l 8] (l 3)).1 rfl
          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
          omega
  · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 5) (l.injective eq),h57⟩
    by_cases h47 : R (l 4) (l 7)
    · by_cases h25 : R (l 2) (l 5)
      · by_cases h13 : R (l 1) (l 3)
        · by_cases h05 : R (l 0) (l 5)
          · by_cases h58 : R (l 5) (l 8)
            · by_cases h36 : R (l 3) (l 6)
              · by_cases h46 : R (l 4) (l 6)
                · exact ⟨⟨[1,2,3,4,6,7,5,8,0].get,by decide⟩,rfl,h13,path 2,path 3,h46,path 6,h75,h58,h05⟩
                · have h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 4) (l.injective eq),h46⟩
                  exact ⟨⟨[1,2,3,6,4,7,5,8,0].get,by decide⟩,rfl,h13,path 2,h36,h64,h47,h75,h58,h05⟩
              · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 3) (l.injective eq),h36⟩
                by_cases h17 : R (l 1) (l 7)
                · exact ⟨⟨[0,2,5,6,3,4,7,8,1].get,by decide⟩,rfl,h05,h25,path 5,h63,path 3,h47,path 7,h17⟩
                · have h71 := (ht (l 7) (l 1)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 1) (l.injective eq),h17⟩
                  by_cases h37 : R (l 3) (l 7)
                  · by_cases h27 : R (l 2) (l 7)
                    · exact ⟨⟨[2,6,7,1,3,4,5,8,0].get,by decide⟩,rfl,h27,path 6,h71,h13,path 3,path 4,h58,h05⟩
                    · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                      exact ⟨⟨[1,6,3,4,7,2,5,8,0].get,by decide⟩,rfl,h13,h63,path 3,h47,h72,h25,h58,h05⟩
                  · have h73 := (ht (l 7) (l 3)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 3) (l.injective eq),h37⟩
                    by_cases h03 : R (l 0) (l 3)
                    · by_cases h35 : R (l 3) (l 5)
                      · exact ⟨⟨[4,6,7,1,2,3,5,8,0].get,by decide⟩,rfl,h47,path 6,h71,path 1,path 2,h35,h58,h05⟩
                      · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
                        have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7,l 8] (l 3)).1 rfl
                        simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                        omega
                    · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
                      exact ⟨⟨[6,7,3,0,1,2,5,8,4].get,by decide⟩,rfl,h63,h73,h30,path 0,path 1,h25,h58,path 4⟩
            · have h85 := (ht (l 8) (l 5)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 5) (l.injective eq),h58⟩
              have improvement := (stable [l 0,l 1,l 2,l 3,l 4] [l 6,l 7,l 8] [] (l 5)).1 rfl
              simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 6 (path 5),on_ 5 6 (path 5),off 7 5 (h75),on_ 7 5 (h75),off 8 5 (h85),on_ 8 5 (h85)] at improvement
              omega
          · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 0) (l.injective eq),h05⟩
            by_cases h37 : R (l 3) (l 7)
            · exact ⟨⟨[2,4,5,0,1,3,7,8,6].get,by decide⟩,rfl,h25,path 4,h50,path 0,h13,h37,path 7,path 6⟩
            · have h73 := (ht (l 7) (l 3)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 3) (l.injective eq),h37⟩
              by_cases h35 : R (l 3) (l 5)
              · by_cases h06 : R (l 0) (l 6)
                · exact ⟨⟨[1,2,3,5,0,6,7,8,4].get,by decide⟩,rfl,h13,path 2,h35,h50,h06,path 6,path 7,h47⟩
                · have h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 0) (l.injective eq),h06⟩
                  by_cases h27 : R (l 2) (l 7)
                  · exact ⟨⟨[5,6,0,1,3,4,7,8,2].get,by decide⟩,rfl,h50,h60,path 0,h13,path 3,h47,path 7,h27⟩
                  · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                    have improvement := (stable [l 0,l 1] [l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 2 (h72),on_ 7 2 (h72),off 7 3 (h73),on_ 7 3 (h73),off 4 7 (h47),on_ 4 7 (h47),off 7 5 (h75),on_ 7 5 (h75),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                    omega
              · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
                by_cases h03 : R (l 0) (l 3)
                · by_cases h38 : R (l 3) (l 8)
                  · exact ⟨⟨[4,6,7,5,0,1,3,8,2].get,by decide⟩,rfl,h47,path 6,h75,h50,path 0,h13,h38,path 2⟩
                  · have h83 := (ht (l 8) (l 3)).mpr ⟨fun eq => (by decide : (8 : Fin 9) ≠ 3) (l.injective eq),h38⟩
                    by_cases h36 : R (l 3) (l 6)
                    · have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6,l 7,l 8] [] (l 3)).1 rfl
                      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 3 6 (h36),on_ 3 6 (h36),off 7 3 (h73),on_ 7 3 (h73),off 8 3 (h83),on_ 8 3 (h83)] at improvement
                      omega
                    · have h63 := (ht (l 6) (l 3)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 3) (l.injective eq),h36⟩
                      have improvement := (stable [l 0,l 1,l 2] [l 4,l 5,l 6] [l 7,l 8] (l 3)).1 rfl
                      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 4 (path 3),on_ 3 4 (path 3),off 5 3 (h53),on_ 5 3 (h53),off 6 3 (h63),on_ 6 3 (h63)] at improvement
                      omega
                · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
                  by_cases h06 : R (l 0) (l 6)
                  · by_cases h16 : R (l 1) (l 6)
                    · exact ⟨⟨[2,5,3,0,1,6,7,8,4].get,by decide⟩,rfl,path 2,h53,h30,path 0,h16,path 6,path 7,h47⟩
                    · have h61 := (ht (l 6) (l 1)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 1) (l.injective eq),h16⟩
                      by_cases h27 : R (l 2) (l 7)
                      · exact ⟨⟨[3,5,0,6,1,2,7,8,4].get,by decide⟩,rfl,h30,h50,h06,h61,path 1,h27,path 7,h47⟩
                      · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                        have improvement := (stable [l 0,l 1] [l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                        simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 2 (h72),on_ 7 2 (h72),off 7 3 (h73),on_ 7 3 (h73),off 4 7 (h47),on_ 4 7 (h47),off 7 5 (h75),on_ 7 5 (h75),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                        omega
                  · have h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 0) (l.injective eq),h06⟩
                    by_cases h27 : R (l 2) (l 7)
                    · exact ⟨⟨[5,6,0,1,3,4,7,8,2].get,by decide⟩,rfl,h50,h60,path 0,h13,path 3,h47,path 7,h27⟩
                    · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                      have improvement := (stable [l 0,l 1] [l 2,l 3,l 4,l 5,l 6] [l 8] (l 7)).2 rfl
                      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 2 (h72),on_ 7 2 (h72),off 7 3 (h73),on_ 7 3 (h73),off 4 7 (h47),on_ 4 7 (h47),off 7 5 (h75),on_ 7 5 (h75),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
                      omega
        · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 1) (l.injective eq),h13⟩
          exact ⟨⟨[0,3,1,2,5,6,7,8,4].get,by decide⟩,rfl,path 0,h31,path 1,h25,path 5,path 6,path 7,h47⟩
      · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 2) (l.injective eq),h25⟩
        by_cases h03 : R (l 0) (l 3)
        · by_cases h13 : R (l 1) (l 3)
          · by_cases h07 : R (l 0) (l 7)
            · exact ⟨⟨[1,2,3,4,5,6,7,8,0].get,by decide⟩,rfl,h13,path 2,path 3,path 4,path 5,path 6,path 7,h07⟩
            · have _h70 := (ht (l 7) (l 0)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 0) (l.injective eq),h07⟩
              by_cases h35 : R (l 3) (l 5)
              · by_cases h02 : R (l 0) (l 2)
                · exact ⟨⟨[0,1,2,3,5,6,7,8,4].get,by decide⟩,rfl,h02,path 1,path 2,h35,path 5,path 6,path 7,h47⟩
                · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 9) ≠ 0) (l.injective eq),h02⟩
                  exact ⟨⟨[1,5,2,0,3,4,7,8,6].get,by decide⟩,rfl,path 1,h52,h20,h03,path 3,h47,path 7,path 6⟩
              · have h53 := (ht (l 5) (l 3)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 3) (l.injective eq),h35⟩
                have improvement := (stable [l 0,l 1] [l 2,l 3,l 4] [l 6,l 7,l 8] (l 5)).2 rfl
                simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 2 (h52),on_ 5 2 (h52),off 5 3 (h53),on_ 5 3 (h53),off 4 5 (path 4),on_ 4 5 (path 4)] at improvement
                omega
          · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 1) (l.injective eq),h13⟩
            by_cases h15 : R (l 1) (l 5)
            · exact ⟨⟨[0,2,3,1,5,6,7,8,4].get,by decide⟩,rfl,h03,path 2,h31,h15,path 5,path 6,path 7,h47⟩
            · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 1) (l.injective eq),h15⟩
              exact ⟨⟨[0,5,1,2,3,4,7,8,6].get,by decide⟩,rfl,path 0,h51,path 1,path 2,path 3,h47,path 7,path 6⟩
        · have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 0) (l.injective eq),h03⟩
          by_cases h13 : R (l 1) (l 3)
          · by_cases h05 : R (l 0) (l 5)
            · exact ⟨⟨[1,2,3,0,5,6,7,8,4].get,by decide⟩,rfl,h13,path 2,h30,h05,path 5,path 6,path 7,h47⟩
            · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 9) ≠ 0) (l.injective eq),h05⟩
              by_cases h06 : R (l 0) (l 6)
              · exact ⟨⟨[1,5,2,3,0,6,7,8,4].get,by decide⟩,rfl,path 1,h52,path 2,h30,h06,path 6,path 7,h47⟩
              · have h60 := (ht (l 6) (l 0)).mpr ⟨fun eq => (by decide : (6 : Fin 9) ≠ 0) (l.injective eq),h06⟩
                by_cases h27 : R (l 2) (l 7)
                · exact ⟨⟨[5,6,0,1,3,4,7,8,2].get,by decide⟩,rfl,h50,h60,path 0,h13,path 3,h47,path 7,h27⟩
                · have _h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 2) (l.injective eq),h27⟩
                  by_cases h24 : R (l 2) (l 4)
                  · exact ⟨⟨[3,5,0,1,2,4,7,8,6].get,by decide⟩,rfl,h30,h50,path 0,path 1,h24,h47,path 7,path 6⟩
                  · have h42 := (ht (l 4) (l 2)).mpr ⟨fun eq => (by decide : (4 : Fin 9) ≠ 2) (l.injective eq),h24⟩
                    have improvement := (stable [l 0,l 1] [l 3,l 4,l 5] [l 6,l 7,l 8] (l 2)).1 rfl
                    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 2 3 (path 2),on_ 2 3 (path 2),off 4 2 (h42),on_ 4 2 (h42),off 5 2 (h52),on_ 5 2 (h52)] at improvement
                    omega
          · have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 9) ≠ 1) (l.injective eq),h13⟩
            have improvement := (stable [] [l 0,l 1,l 2] [l 4,l 5,l 6,l 7,l 8] (l 3)).2 rfl
            simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 3 0 (h30),on_ 3 0 (h30),off 3 1 (h31),on_ 3 1 (h31),off 2 3 (path 2),on_ 2 3 (path 2)] at improvement
            omega
    · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 9) ≠ 4) (l.injective eq),h47⟩
      have improvement := (stable [l 0,l 1,l 2,l 3] [l 4,l 5,l 6] [l 8] (l 7)).2 rfl
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 4 (h74),on_ 7 4 (h74),off 7 5 (h75),on_ 7 5 (h75),off 6 7 (path 6),on_ 6 7 (path 6)] at improvement
      omega

theorem lastNine (R : V → V → Prop) (ht : Tournament R) (l : Fin 9 ↪ V)
    (path : ∀ i : Fin 8, R (l i.castSucc) (l i.succ))
    (best : Best R ([0,1,2,3,4,5,6,7,8].map l)) :
    ∃ f : Fin 9 ↪ Fin 9, f 7 = 8 ∧ patternNine R (f.trans l) :=
  localNine R ht l path (stable_of_best best)

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior

import Sumner_MedianWindow

namespace SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long
open Median
variable {V : Type}

/-- A thick slot receives edges at its first vertex and sends them from its last. -/
def port (R : V → V → Prop) (l : Fin 10 → V) (z : V) (i j : Fin 10) : Prop :=
  if i=3 then R z (l j) else R (l i) (l j)

def Links (E : Fin 10 → Fin 10 → Prop) (w : Fin 10 → Fin 10) : Prop :=
  E (w 0) (w 2) ∧ E (w 1) (w 2) ∧ E (w 2) (w 3) ∧ E (w 3) (w 4) ∧ E (w 4) (w 5) ∧ E (w 5) (w 6) ∧ E (w 6) (w 7) ∧ E (w 7) (w 8) ∧ E (w 9) (w 7)

set_option maxHeartbeats 6000000 in
/-- Reduce all lengths of the middle to one slot. Its role c may be the
first fork or an interior spine vertex, always strictly before the second fork. -/
theorem ten_slots (R : V → V → Prop) (ht : Tournament R) (l : Fin 10 ↪ V) (z : V)
    (h01 : R (l 0) (l 1)) (h12 : R (l 1) (l 2)) (h23 : R (l 2) (l 3))
    (join_ : R z (l 4))
    (h45 : R (l 4) (l 5)) (h56 : R (l 5) (l 6)) (h67 : R (l 6) (l 7))
    (h78 : R (l 7) (l 8)) (h89 : R (l 8) (l 9))
    (left : Best R ([0,1,2,3].map l)) (right : Best R ([4,5,6,7,8,9].map l)) :
    ∃ (w : Fin 10 ↪ Fin 10) (c : Fin 10), (2 ≤ c.val ∧ c.val < 7) ∧ w c = 3 ∧
      w 8 = 9 ∧ Links (port R l z) w := by
  classical
  have off (i j : Fin 10) (h : R (l i) (l j)) : back R (l i) (l j) = 0 := by
    simp [back,((ht _ _).mp h).2]
  have on_ (i j : Fin 10) (h : R (l i) (l j)) : back R (l j) (l i) = 1 := by
    simp [back,h]
  by_cases h02 : R (l 0) (l 2)
  · by_cases h68 : R (l 6) (l 8)
    · exact ⟨⟨[0,1,2,3,4,5,6,8,9,7].get,by decide⟩,3,by decide,rfl,rfl,h02,h12,h23,join_,h45,h56,h68,h89,h78⟩
    · have h86 := (ht (l 8) (l 6)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 6) (l.injective eq),h68⟩
      by_cases h69 : R (l 6) (l 9)
      · by_cases h47 : R (l 4) (l 7)
        · exact ⟨⟨[0,1,2,3,4,7,8,6,9,5].get,by decide⟩,3,by decide,rfl,rfl,h02,h12,h23,join_,h47,h78,h86,h69,h56⟩
        · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 4) (l.injective eq),h47⟩
          by_cases h58 : R (l 5) (l 8)
          · by_cases h46 : R (l 4) (l 6)
            · exact ⟨⟨[0,1,2,3,4,6,7,8,9,5].get,by decide⟩,3,by decide,rfl,rfl,h02,h12,h23,join_,h46,h67,h78,h89,h58⟩
            · have h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 10) ≠ 4) (l.injective eq),h46⟩
              have improvement := right _ ((show ([5,6,7,4,8,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
              simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 4 5 (h45),on_ 4 5 (h45),off 6 4 (h64),on_ 6 4 (h64),off 7 4 (h74),on_ 7 4 (h74)] at improvement
              omega
          · have h85 := (ht (l 8) (l 5)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 5) (l.injective eq),h58⟩
            have improvement := right _ ((show ([4,8,5,6,7,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 8 5 (h85),on_ 8 5 (h85),off 8 6 (h86),on_ 8 6 (h86),off 7 8 (h78),on_ 7 8 (h78)] at improvement
            omega
      · have h96 := (ht (l 9) (l 6)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 6) (l.injective eq),h69⟩
        have improvement := right _ ((show ([4,5,7,8,9,6] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
        simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 7 (h67),on_ 6 7 (h67),off 8 6 (h86),on_ 8 6 (h86),off 9 6 (h96),on_ 9 6 (h96)] at improvement
        omega
  · have h20 := (ht (l 2) (l 0)).mpr ⟨fun eq => (by decide : (2 : Fin 10) ≠ 0) (l.injective eq),h02⟩
    have h03 : R (l 0) (l 3) := by
      by_contra bad
      have h30 := (ht (l 3) (l 0)).mpr ⟨fun eq => (by decide : (3 : Fin 10) ≠ 0) (l.injective eq),bad⟩
      have improvement := left _ ((show ([1,2,3,0] : List (Fin 10)).Perm [0,1,2,3] by decide).map l)
      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 0 1 (h01),on_ 0 1 (h01),off 2 0 (h20),on_ 2 0 (h20),off 3 0 (h30),on_ 3 0 (h30)] at improvement
      omega
    have h13 : R (l 1) (l 3) := by
      by_contra bad
      have h31 := (ht (l 3) (l 1)).mpr ⟨fun eq => (by decide : (3 : Fin 10) ≠ 1) (l.injective eq),bad⟩
      have improvement := left _ ((show ([2,0,3,1] : List (Fin 10)).Perm [0,1,2,3] by decide).map l)
      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 2 0 (h20),on_ 2 0 (h20),off 1 2 (h12),on_ 1 2 (h12),off 3 1 (h31),on_ 3 1 (h31)] at improvement
      omega
    by_cases h68 : R (l 6) (l 8)
    · by_cases h58 : R (l 5) (l 8)
      · by_cases h27 : R (l 2) (l 7)
        · by_cases h25 : R (l 2) (l 5)
          · by_cases h07 : R (l 0) (l 7)
            · by_cases h05 : R (l 0) (l 5)
              · by_cases h15 : R (l 1) (l 5)
                · by_cases h18 : R (l 1) (l 8)
                  · exact ⟨⟨[0,2,3,4,5,6,7,8,9,1].get,by decide⟩,2,by decide,rfl,rfl,h03,h23,join_,h45,h56,h67,h78,h89,h18⟩
                  · have h81 := (ht (l 8) (l 1)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 1) (l.injective eq),h18⟩
                    by_cases h79 : R (l 7) (l 9)
                    · exact ⟨⟨[0,8,1,3,4,5,6,7,9,2].get,by decide⟩,3,by decide,rfl,rfl,h01,h81,h13,join_,h45,h56,h67,h79,h27⟩
                    · have h97 := (ht (l 9) (l 7)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 7) (l.injective eq),h79⟩
                      by_cases h59 : R (l 5) (l 9)
                      · exact ⟨⟨[6,7,8,1,2,3,4,5,9,0].get,by decide⟩,5,by decide,rfl,rfl,h68,h78,h81,h12,h23,join_,h45,h59,h05⟩
                      · have h95 := (ht (l 9) (l 5)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 5) (l.injective eq),h59⟩
                        by_cases h57 : R (l 5) (l 7)
                        · by_cases h46 : R (l 4) (l 6)
                          · by_cases h69 : R (l 6) (l 9)
                            · exact ⟨⟨[0,2,7,8,1,3,4,6,9,5].get,by decide⟩,5,by decide,rfl,rfl,h07,h27,h78,h81,h13,join_,h46,h69,h56⟩
                            · have h96 := (ht (l 9) (l 6)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 6) (l.injective eq),h69⟩
                              have improvement := right _ ((show ([4,5,9,6,7,8] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                              simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 9 6 (h96),on_ 9 6 (h96),off 9 7 (h97),on_ 9 7 (h97),off 8 9 (h89),on_ 8 9 (h89)] at improvement
                              omega
                          · have h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 10) ≠ 4) (l.injective eq),h46⟩
                            have improvement := right _ ((show ([6,4,9,5,7,8] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 4 (h64),on_ 6 4 (h64),off 5 6 (h56),on_ 5 6 (h56),off 9 5 (h95),on_ 9 5 (h95),off 9 7 (h97),on_ 9 7 (h97),off 8 9 (h89),on_ 8 9 (h89)] at improvement
                            omega
                        · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 5) (l.injective eq),h57⟩
                          have improvement := right _ ((show ([4,6,9,7,5,8] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                          simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 6 (h56),on_ 5 6 (h56),off 7 5 (h75),on_ 7 5 (h75),off 9 5 (h95),on_ 9 5 (h95),off 9 7 (h97),on_ 9 7 (h97),off 8 9 (h89),on_ 8 9 (h89)] at improvement
                          omega
                · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 1) (l.injective eq),h15⟩
                  by_cases h17 : R (l 1) (l 7)
                  · exact ⟨⟨[0,2,3,4,5,1,7,8,9,6].get,by decide⟩,2,by decide,rfl,rfl,h03,h23,join_,h45,h51,h17,h78,h89,h68⟩
                  · have h71 := (ht (l 7) (l 1)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 1) (l.injective eq),h17⟩
                    exact ⟨⟨[0,7,1,2,3,4,5,8,9,6].get,by decide⟩,4,by decide,rfl,rfl,h01,h71,h12,h23,join_,h45,h58,h89,h68⟩
              · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 0) (l.injective eq),h05⟩
                exact ⟨⟨[1,2,3,4,5,0,7,8,9,6].get,by decide⟩,2,by decide,rfl,rfl,h13,h23,join_,h45,h50,h07,h78,h89,h68⟩
            · have h70 := (ht (l 7) (l 0)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 0) (l.injective eq),h07⟩
              exact ⟨⟨[2,7,0,1,3,4,5,8,9,6].get,by decide⟩,4,by decide,rfl,rfl,h20,h70,h01,h13,join_,h45,h58,h89,h68⟩
          · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 2) (l.injective eq),h25⟩
            exact ⟨⟨[0,1,3,4,5,2,7,8,9,6].get,by decide⟩,2,by decide,rfl,rfl,h03,h13,join_,h45,h52,h27,h78,h89,h68⟩
        · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 2) (l.injective eq),h27⟩
          exact ⟨⟨[1,7,2,0,3,4,5,8,9,6].get,by decide⟩,4,by decide,rfl,rfl,h12,h72,h20,h03,join_,h45,h58,h89,h68⟩
      · have h85 := (ht (l 8) (l 5)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 5) (l.injective eq),h58⟩
        by_cases h46 : R (l 4) (l 6)
        · by_cases h25 : R (l 2) (l 5)
          · by_cases h05 : R (l 0) (l 5)
            · by_cases h15 : R (l 1) (l 5)
              · by_cases h59 : R (l 5) (l 9)
                · exact ⟨⟨[1,2,3,4,6,7,8,5,9,0].get,by decide⟩,2,by decide,rfl,rfl,h13,h23,join_,h46,h67,h78,h85,h59,h05⟩
                · have h95 := (ht (l 9) (l 5)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 5) (l.injective eq),h59⟩
                  by_cases h57 : R (l 5) (l 7)
                  · by_cases h79 : R (l 7) (l 9)
                    · by_cases h48 : R (l 4) (l 8)
                      · by_cases h27 : R (l 2) (l 7)
                        · exact ⟨⟨[0,1,3,4,6,8,5,7,9,2].get,by decide⟩,2,by decide,rfl,rfl,h03,h13,join_,h46,h68,h85,h57,h79,h27⟩
                        · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 2) (l.injective eq),h27⟩
                          exact ⟨⟨[0,1,5,7,2,3,4,8,9,6].get,by decide⟩,5,by decide,rfl,rfl,h05,h15,h57,h72,h23,join_,h48,h89,h68⟩
                      · by_cases h28 : R (l 2) (l 8)
                        · exact ⟨⟨[0,1,3,4,5,6,7,8,9,2].get,by decide⟩,2,by decide,rfl,rfl,h03,h13,join_,h45,h56,h67,h78,h89,h28⟩
                        · have h82 := (ht (l 8) (l 2)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 2) (l.injective eq),h28⟩
                          exact ⟨⟨[1,8,2,0,3,4,5,7,9,6].get,by decide⟩,4,by decide,rfl,rfl,h12,h82,h20,h03,join_,h45,h57,h79,h67⟩
                    · have h97 := (ht (l 9) (l 7)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 7) (l.injective eq),h79⟩
                      have improvement := right _ ((show ([4,6,8,9,5,7] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 6 (h56),on_ 5 6 (h56),off 8 5 (h85),on_ 8 5 (h85),off 9 5 (h95),on_ 9 5 (h95),off 7 8 (h78),on_ 7 8 (h78),off 9 7 (h97),on_ 9 7 (h97)] at improvement
                      omega
                  · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 5) (l.injective eq),h57⟩
                    have improvement := right _ ((show ([4,6,7,8,5,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                    simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 5 6 (h56),on_ 5 6 (h56),off 7 5 (h75),on_ 7 5 (h75),off 8 5 (h85),on_ 8 5 (h85)] at improvement
                    omega
              · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 1) (l.injective eq),h15⟩
                exact ⟨⟨[0,5,1,2,3,4,6,8,9,7].get,by decide⟩,4,by decide,rfl,rfl,h01,h51,h12,h23,join_,h46,h68,h89,h78⟩
            · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 0) (l.injective eq),h05⟩
              exact ⟨⟨[2,5,0,1,3,4,6,8,9,7].get,by decide⟩,4,by decide,rfl,rfl,h20,h50,h01,h13,join_,h46,h68,h89,h78⟩
          · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 2) (l.injective eq),h25⟩
            exact ⟨⟨[1,5,2,0,3,4,6,8,9,7].get,by decide⟩,4,by decide,rfl,rfl,h12,h52,h20,h03,join_,h46,h68,h89,h78⟩
        · have h64 := (ht (l 6) (l 4)).mpr ⟨fun eq => (by decide : (6 : Fin 10) ≠ 4) (l.injective eq),h46⟩
          by_cases h79 : R (l 7) (l 9)
          · by_cases h47 : R (l 4) (l 7)
            · by_cases h25 : R (l 2) (l 5)
              · by_cases h05 : R (l 0) (l 5)
                · by_cases h15 : R (l 1) (l 5)
                  · by_cases h48 : R (l 4) (l 8)
                    · by_cases h57 : R (l 5) (l 7)
                      · by_cases h27 : R (l 2) (l 7)
                        · exact ⟨⟨[0,1,3,4,8,5,6,7,9,2].get,by decide⟩,2,by decide,rfl,rfl,h03,h13,join_,h48,h85,h56,h67,h79,h27⟩
                        · have h72 := (ht (l 7) (l 2)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 2) (l.injective eq),h27⟩
                          exact ⟨⟨[0,1,5,7,2,3,4,8,9,6].get,by decide⟩,5,by decide,rfl,rfl,h05,h15,h57,h72,h23,join_,h48,h89,h68⟩
                      · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 5) (l.injective eq),h57⟩
                        have improvement := right _ ((show ([6,4,7,5,8,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                        simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 4 (h64),on_ 6 4 (h64),off 5 6 (h56),on_ 5 6 (h56),off 7 5 (h75),on_ 7 5 (h75)] at improvement
                        omega
                    · have h84 := (ht (l 8) (l 4)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 4) (l.injective eq),h48⟩
                      have improvement := right _ ((show ([6,8,4,5,7,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
                      simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 4 (h64),on_ 6 4 (h64),off 8 4 (h84),on_ 8 4 (h84),off 5 6 (h56),on_ 5 6 (h56),off 8 5 (h85),on_ 8 5 (h85),off 7 8 (h78),on_ 7 8 (h78)] at improvement
                      omega
                  · have h51 := (ht (l 5) (l 1)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 1) (l.injective eq),h15⟩
                    exact ⟨⟨[0,8,5,1,2,3,4,7,9,6].get,by decide⟩,5,by decide,rfl,rfl,h05,h85,h51,h12,h23,join_,h47,h79,h67⟩
                · have h50 := (ht (l 5) (l 0)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 0) (l.injective eq),h05⟩
                  exact ⟨⟨[2,8,5,0,1,3,4,7,9,6].get,by decide⟩,5,by decide,rfl,rfl,h25,h85,h50,h01,h13,join_,h47,h79,h67⟩
              · have h52 := (ht (l 5) (l 2)).mpr ⟨fun eq => (by decide : (5 : Fin 10) ≠ 2) (l.injective eq),h25⟩
                exact ⟨⟨[1,5,2,0,3,4,7,8,9,6].get,by decide⟩,4,by decide,rfl,rfl,h12,h52,h20,h03,join_,h47,h78,h89,h68⟩
            · have h74 := (ht (l 7) (l 4)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 4) (l.injective eq),h47⟩
              have improvement := right _ ((show ([5,6,7,4,8,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
              simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 4 5 (h45),on_ 4 5 (h45),off 6 4 (h64),on_ 6 4 (h64),off 7 4 (h74),on_ 7 4 (h74)] at improvement
              omega
          · have h97 := (ht (l 9) (l 7)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 7) (l.injective eq),h79⟩
            have improvement := right _ ((show ([6,4,8,5,9,7] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 6 4 (h64),on_ 6 4 (h64),off 5 6 (h56),on_ 5 6 (h56),off 8 5 (h85),on_ 8 5 (h85),off 7 8 (h78),on_ 7 8 (h78),off 9 7 (h97),on_ 9 7 (h97)] at improvement
            omega
    · have h86 := (ht (l 8) (l 6)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 6) (l.injective eq),h68⟩
      by_cases h58 : R (l 5) (l 8)
      · by_cases h79 : R (l 7) (l 9)
        · by_cases h57 : R (l 5) (l 7)
          · by_cases h28 : R (l 2) (l 8)
            · exact ⟨⟨[0,1,3,4,5,6,7,8,9,2].get,by decide⟩,2,by decide,rfl,rfl,h03,h13,join_,h45,h56,h67,h78,h89,h28⟩
            · have h82 := (ht (l 8) (l 2)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 2) (l.injective eq),h28⟩
              exact ⟨⟨[1,8,2,0,3,4,5,7,9,6].get,by decide⟩,4,by decide,rfl,rfl,h12,h82,h20,h03,join_,h45,h57,h79,h67⟩
          · have h75 := (ht (l 7) (l 5)).mpr ⟨fun eq => (by decide : (7 : Fin 10) ≠ 5) (l.injective eq),h57⟩
            have improvement := right _ ((show ([4,7,5,8,6,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
            simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 7 5 (h75),on_ 7 5 (h75),off 6 7 (h67),on_ 6 7 (h67),off 8 6 (h86),on_ 8 6 (h86)] at improvement
            omega
        · have h97 := (ht (l 9) (l 7)).mpr ⟨fun eq => (by decide : (9 : Fin 10) ≠ 7) (l.injective eq),h79⟩
          have improvement := right _ ((show ([4,5,8,6,9,7] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
          simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 8 6 (h86),on_ 8 6 (h86),off 7 8 (h78),on_ 7 8 (h78),off 9 7 (h97),on_ 9 7 (h97)] at improvement
          omega
      · have h85 := (ht (l 8) (l 5)).mpr ⟨fun eq => (by decide : (8 : Fin 10) ≠ 5) (l.injective eq),h58⟩
        have improvement := right _ ((show ([4,8,5,6,7,9] : List (Fin 10)).Perm [4,5,6,7,8,9] by decide).map l)
        simp only [List.map_cons,List.map_nil,cost_nil,cost_cons,row,List.sum_cons,List.sum_nil,off 8 5 (h85),on_ 8 5 (h85),off 8 6 (h86),on_ 8 6 (h86),off 7 8 (h78),on_ 7 8 (h78)] at improvement
        omega

end SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long

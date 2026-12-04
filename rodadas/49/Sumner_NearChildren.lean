import Sumner_NearPieces

namespace SumnerLocal.ThreeArmBounds.Pivot.NearLeaf
open SinkExtension

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private noncomputable def gradecase0In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case0In : Universal (edge g1) 32 := by
  apply ScoreSeed.by_scores ([g1at7, g1at0] : List (Rule (edge g1))).get 32 13 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g1) gradecase0In 32 13 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (16,0,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g1) (edge g2) gradecase0In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase0Out : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case0Out : Universal (edge g23) 32 := by
  apply ScoreSeed.by_scores ([g23at7, g23at0, g23at2] : List (Rule (edge g23))).get 32 13 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g23) gradecase0Out 32 13 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (5,3,true,0), (16,0,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g23) (edge g2) gradecase0Out {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase1In : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 0, 0, 16, 16, 0, 0, 0]).get
theorem case1In : Universal (edge g34) 32 := by
  apply ScoreSeed.by_scores ([g34at7, g34at0] : List (Rule (edge g34))).get 32 11 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g34) gradecase1In 32 11 17 {7, 8, 9, 12, 13}
    [(0,7,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (16,1,false,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g34) (edge g35) gradecase1In {7, 8, 9, 12, 13} ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 0, 0, 0]).get
    8 16 17 (by exact @boundg35) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase1Out : Fin 17 → ℕ := ([0, 12, 0, 0, 0, 0, 0, 16, 16, 16, 0, 0, 16, 16, 0, 0, 0]).get
theorem case1Out : Universal (edge g45) 32 := by
  apply ScoreSeed.by_scores ([g45at7, g45at0] : List (Rule (edge g45))).get 32 11 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g45) gradecase1Out 32 11 17 {7, 8, 9, 12, 13}
    [(0,7,true,0), (1,0,false,8), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,1,true,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g45) (edge g35) gradecase1Out {7, 8, 9, 12, 13} ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 0, 0, 0]).get
    8 16 17 (by exact @boundg35) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase2In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case2In : Universal (edge g52) 32 := by
  apply ScoreSeed.by_scores ([g52at7, g52at2] : List (Rule (edge g52))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g52) gradecase2In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,2,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g52) (edge g2) gradecase2In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase2Out : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case2Out : Universal (edge g62) 32 := by
  apply ScoreSeed.by_scores ([g62at7, g62at0, g62at2] : List (Rule (edge g62))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g62) gradecase2Out 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,2,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g62) (edge g2) gradecase2Out {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase3In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case3In : Universal (edge g71) 32 := by
  apply ScoreSeed.by_scores ([g71at7, g71at0] : List (Rule (edge g71))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g71) gradecase3In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,false,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g71) (edge g2) gradecase3In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase3Out : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case3Out : Universal (edge g78) 32 := by
  apply ScoreSeed.by_scores ([g78at7, g78at2] : List (Rule (edge g78))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g78) gradecase3Out 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g78) (edge g2) gradecase3Out {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase4In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case4In : Universal (edge g85) 32 := by
  apply ScoreSeed.by_scores ([g85at7, g85at2] : List (Rule (edge g85))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g85) gradecase4In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,4,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g85) (edge g2) gradecase4In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase4Out : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 0, 0, 16, 16, 0, 0, 0]).get
theorem case4Out : Universal (edge g92) 32 := by
  apply ScoreSeed.by_scores ([g92at7, g92at2] : List (Rule (edge g92))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g92) gradecase4Out 32 12 17 {7, 8, 9, 12, 13}
    [(0,7,true,0), (10,9,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,4,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g92) (edge g35) gradecase4Out {7, 8, 9, 12, 13} ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 0, 0, 0]).get
    8 16 17 (by exact @boundg35) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase7In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case7In : Universal (edge g99) 32 := by
  apply ScoreSeed.by_scores ([g99at7, g99at0, g99at1] : List (Rule (edge g99))).get 32 12 16 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g99) gradecase7In 32 12 16 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,7,false,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g99) (edge g2) gradecase7In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 16 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase7Out : Fin 17 → ℕ := ([16, 16, 16, 16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case7Out : Universal (edge g112) 32 := by
  apply ScoreSeed.by_scores ([g112at7, g112at0] : List (Rule (edge g112))).get 32 12 16 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g112) gradecase7Out 32 12 16 {0, 1, 2, 3, 7}
    [(8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,7,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g112) (edge g113) gradecase7Out {0, 1, 2, 3, 7} ([0, 1, 2, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    8 16 16 (by exact @boundg113) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase8In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case8In : Universal (edge g121) 32 := by
  apply ScoreSeed.by_scores ([g121at7, g121at0] : List (Rule (edge g121))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g121) gradecase8In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,8,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g121) (edge g2) gradecase8In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase8Out : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case8Out : Universal (edge g129) 32 := by
  apply ScoreSeed.by_scores ([g129at7, g129at0] : List (Rule (edge g129))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g129) gradecase8Out 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,8,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g129) (edge g2) gradecase8Out {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase9In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case9In : Universal (edge g135) 32 := by
  apply ScoreSeed.by_scores ([g135at7, g135at0] : List (Rule (edge g135))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g135) gradecase9In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,9,false,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g135) (edge g2) gradecase9In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase9Out : Fin 17 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 0, 0, 16, 16, 0, 0, 0]).get
theorem case9Out : Universal (edge g143) 32 := by
  apply ScoreSeed.by_scores ([g143at7, g143at0] : List (Rule (edge g143))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g143) gradecase9Out 32 12 17 {7, 8, 9, 12, 13}
    [(0,7,true,0), (10,9,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (11,9,true,0), (16,9,true,0), (14,13,true,0), (15,13,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g143) (edge g35) gradecase9Out {7, 8, 9, 12, 13} ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 3, 4, 0, 0, 0]).get
    8 16 17 (by exact @boundg35) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase10In : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case10In : Universal (edge g151) 32 := by
  apply ScoreSeed.by_scores ([g151at7, g151at0] : List (Rule (edge g151))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g151) gradecase10In 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (4,3,true,0), (16,10,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g151) (edge g2) gradecase10In {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)

private noncomputable def gradecase10Out : Fin 17 → ℕ := ([0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
theorem case10Out : Universal (edge g160) 32 := by
  apply ScoreSeed.by_scores ([g160at7, g160at0] : List (Rule (edge g160))).get 32 12 17 (by decide)
  intro R ht scores
  apply ScoreSeed.run (edge g160) gradecase10Out 32 12 17 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,7,true,0), (9,8,false,0), (13,12,false,0), (10,9,true,0), (11,9,true,0), (14,13,true,0), (15,13,true,0), (16,10,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht scores
  exact ScoreSeed.start (edge g160) (edge g2) gradecase10Out {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @boundg2) (by decide) (by decide) (by decide)
    R ht (fun v => (scores v).2) (by decide) (by decide)


end SumnerLocal.ThreeArmBounds.Pivot.NearLeaf

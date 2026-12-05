import Mathlib.Data.List.Nodup
import Sumner_ShortT0Group0
import Sumner_ShortT0Group1
import Sumner_ShortT0Group2
import Sumner_ShortT0Group3
import Sumner_ShortT0Group4
import Sumner_ShortT0Group5
import Sumner_ShortT0Group6
import Sumner_ShortT1Group0
import Sumner_ShortT1Group1
import Sumner_ShortT1Group2
import Sumner_ShortT1Group3
import Sumner_ShortT1Group4
import Sumner_ShortT1Group5
import Sumner_ShortT1Group6
import Sumner_ShortT2Group0
import Sumner_ShortT2Group1
import Sumner_ShortT2Group2
import Sumner_ShortT2Group3
import Sumner_ShortT2Group4
import Sumner_ShortT2Group5
import Sumner_ShortT2Group6

namespace SumnerLocal.ThreeArmBounds.Pivot.ShortWindow
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def code (c : Cell) : ℕ := 242*c.leaves.val + 2*c.index.val + c.sign.toNat

private structure Checked (lo hi length : ℕ) where
  rows : List Cell
  size : rows.length = length
  nodup : (rows.map code).Nodup
  within : ∀ k ∈ rows.map code, lo ≤ k ∧ k < hi

private theorem within_of_all {keys : List ℕ} {lo hi : ℕ}
    (ok : keys.all (fun k => decide (lo ≤ k ∧ k < hi)) = true) :
    ∀ k ∈ keys, lo ≤ k ∧ k < hi :=
  fun k hk => of_decide_eq_true (List.all_eq_true.mp ok k hk)

private theorem count_in_block {t n : ℕ}
    (b : Checked (242*t) (242*(t+1)) n) (c : Cell) (h : c ∈ b.rows) : c.leaves.val=t := by
  have hk := b.within (code c) (List.mem_map_of_mem code h)
  have hi := c.index.isLt
  cases hs : c.sign <;> simp [code, hs, Bool.toNat] at hk <;> omega

private def join {lo mid hi a b : ℕ} (left : Checked lo mid a)
    (right : Checked mid hi b) (low : lo ≤ mid) (high : mid ≤ hi) : Checked lo hi (a+b) where
  rows := left.rows ++ right.rows
  size := by rw [List.length_append, left.size, right.size]
  nodup := by
    rw [List.map_append]
    apply left.nodup.append right.nodup
    apply List.disjoint_left.mpr
    intro k h₁ h₂
    exact (Nat.not_lt_of_ge (right.within k h₂).1) (left.within k h₁).2
  within := by
    intro k hk
    rw [List.map_append, List.mem_append] at hk
    rcases hk with h | h
    · obtain ⟨a₁,a₂⟩ := left.within k h
      exact ⟨a₁, lt_of_lt_of_le a₂ high⟩
    · obtain ⟨b₁,b₂⟩ := right.within k h
      exact ⟨le_trans low b₁, b₂⟩

private def part0_00Rows : List Cell := [
  ShortT0Group0.cell1s0,
  ShortT0Group0.cell1s1,
  ShortT0Group0.cell2s0,
  ShortT0Group0.cell2s1,
  ShortT0Group0.cell3s0,
  ShortT0Group0.cell3s1,
  ShortT0Group0.cell4s0,
  ShortT0Group0.cell4s1]

private def part0_00 : Checked 0 10 8 where
  rows := part0_00Rows
  size := rfl
  nodup := by
    change ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ), 0 ≤ k ∧ k < 10
    apply within_of_all
    decide

private def part0_01Rows : List Cell := [
  ShortT0Group0.cell5s0,
  ShortT0Group0.cell5s1,
  ShortT0Group0.cell6s0,
  ShortT0Group0.cell6s1,
  ShortT0Group0.cell7s0,
  ShortT0Group0.cell7s1,
  ShortT0Group0.cell8s0,
  ShortT0Group0.cell8s1]

private def part0_01 : Checked 10 20 8 where
  rows := part0_01Rows
  size := rfl
  nodup := by
    change ([10, 11, 12, 13, 14, 15, 16, 17] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17] : List ℕ), 10 ≤ k ∧ k < 20
    apply within_of_all
    decide

private def part0_02Rows : List Cell := [
  ShortT0Group0.cell10s0,
  ShortT0Group0.cell10s1,
  ShortT0Group0.cell11s0,
  ShortT0Group0.cell11s1,
  ShortT0Group0.cell16s0,
  ShortT0Group0.cell16s1,
  ShortT0Group0.cell17s0,
  ShortT0Group0.cell17s1]

private def part0_02 : Checked 20 41 8 where
  rows := part0_02Rows
  size := rfl
  nodup := by
    change ([20, 21, 22, 23, 32, 33, 34, 35] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([20, 21, 22, 23, 32, 33, 34, 35] : List ℕ), 20 ≤ k ∧ k < 41
    apply within_of_all
    decide

private def part0_03Rows : List Cell := [
  ShortT0Group1.cell20s1,
  ShortT0Group1.cell21s1,
  ShortT0Group1.cell26s0,
  ShortT0Group1.cell26s1,
  ShortT0Group1.cell27s0,
  ShortT0Group1.cell27s1,
  ShortT0Group1.cell28s0,
  ShortT0Group1.cell28s1]

private def part0_03 : Checked 41 58 8 where
  rows := part0_03Rows
  size := rfl
  nodup := by
    change ([41, 43, 52, 53, 54, 55, 56, 57] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([41, 43, 52, 53, 54, 55, 56, 57] : List ℕ), 41 ≤ k ∧ k < 58
    apply within_of_all
    decide

private def part0_04Rows : List Cell := [
  ShortT0Group1.cell29s0,
  ShortT0Group1.cell29s1,
  ShortT0Group1.cell31s0,
  ShortT0Group1.cell32s0,
  ShortT0Group1.cell32s1,
  ShortT0Group1.cell33s0,
  ShortT0Group1.cell33s1,
  ShortT0Group1.cell34s1]

private def part0_04 : Checked 58 71 8 where
  rows := part0_04Rows
  size := rfl
  nodup := by
    change ([58, 59, 62, 64, 65, 66, 67, 69] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([58, 59, 62, 64, 65, 66, 67, 69] : List ℕ), 58 ≤ k ∧ k < 71
    apply within_of_all
    decide

private def part0_05Rows : List Cell := [
  ShortT0Group1.cell35s1,
  ShortT0Group1.cell38s0,
  ShortT0Group1.cell38s1,
  ShortT0Group2.cell40s0,
  ShortT0Group2.cell40s1,
  ShortT0Group2.cell41s0,
  ShortT0Group2.cell42s0,
  ShortT0Group2.cell45s0]

private def part0_05 : Checked 71 100 8 where
  rows := part0_05Rows
  size := rfl
  nodup := by
    change ([71, 76, 77, 80, 81, 82, 84, 90] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([71, 76, 77, 80, 81, 82, 84, 90] : List ℕ), 71 ≤ k ∧ k < 100
    apply within_of_all
    decide

private def part0_06Rows : List Cell := [
  ShortT0Group2.cell50s0,
  ShortT0Group2.cell50s1,
  ShortT0Group2.cell51s0,
  ShortT0Group2.cell51s1,
  ShortT0Group2.cell52s0,
  ShortT0Group2.cell52s1,
  ShortT0Group2.cell53s0,
  ShortT0Group2.cell53s1]

private def part0_06 : Checked 100 136 8 where
  rows := part0_06Rows
  size := rfl
  nodup := by
    change ([100, 101, 102, 103, 104, 105, 106, 107] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([100, 101, 102, 103, 104, 105, 106, 107] : List ℕ), 100 ≤ k ∧ k < 136
    apply within_of_all
    decide

private def part0_07Rows : List Cell := [
  ShortT0Group3.cell68s0,
  ShortT0Group3.cell71s0,
  ShortT0Group3.cell72s0,
  ShortT0Group3.cell76s0,
  ShortT0Group3.cell77s0,
  ShortT0Group3.cell77s1,
  ShortT0Group3.cell78s0,
  ShortT0Group3.cell78s1]

private def part0_07 : Checked 136 158 8 where
  rows := part0_07Rows
  size := rfl
  nodup := by
    change ([136, 142, 144, 152, 154, 155, 156, 157] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([136, 142, 144, 152, 154, 155, 156, 157] : List ℕ), 136 ≤ k ∧ k < 158
    apply within_of_all
    decide

private def part0_08Rows : List Cell := [
  ShortT0Group3.cell79s0,
  ShortT0Group3.cell79s1,
  ShortT0Group4.cell80s0,
  ShortT0Group4.cell80s1,
  ShortT0Group4.cell81s0,
  ShortT0Group4.cell81s1,
  ShortT0Group4.cell82s0,
  ShortT0Group4.cell82s1]

private def part0_08 : Checked 158 166 8 where
  rows := part0_08Rows
  size := rfl
  nodup := by
    change ([158, 159, 160, 161, 162, 163, 164, 165] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([158, 159, 160, 161, 162, 163, 164, 165] : List ℕ), 158 ≤ k ∧ k < 166
    apply within_of_all
    decide

private def part0_09Rows : List Cell := [
  ShortT0Group4.cell83s0,
  ShortT0Group4.cell83s1,
  ShortT0Group4.cell84s0,
  ShortT0Group4.cell84s1,
  ShortT0Group4.cell85s0,
  ShortT0Group4.cell85s1,
  ShortT0Group4.cell88s0,
  ShortT0Group4.cell88s1]

private def part0_09 : Checked 166 178 8 where
  rows := part0_09Rows
  size := rfl
  nodup := by
    change ([166, 167, 168, 169, 170, 171, 176, 177] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([166, 167, 168, 169, 170, 171, 176, 177] : List ℕ), 166 ≤ k ∧ k < 178
    apply within_of_all
    decide

private def part0_10Rows : List Cell := [
  ShortT0Group4.cell89s0,
  ShortT0Group4.cell89s1,
  ShortT0Group4.cell90s0,
  ShortT0Group4.cell90s1,
  ShortT0Group4.cell91s0,
  ShortT0Group4.cell91s1,
  ShortT0Group4.cell92s1,
  ShortT0Group4.cell93s1]

private def part0_10 : Checked 178 189 8 where
  rows := part0_10Rows
  size := rfl
  nodup := by
    change ([178, 179, 180, 181, 182, 183, 185, 187] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([178, 179, 180, 181, 182, 183, 185, 187] : List ℕ), 178 ≤ k ∧ k < 189
    apply within_of_all
    decide

private def part0_11Rows : List Cell := [
  ShortT0Group4.cell94s1,
  ShortT0Group4.cell97s0,
  ShortT0Group4.cell98s0,
  ShortT0Group5.cell100s0,
  ShortT0Group5.cell101s0,
  ShortT0Group5.cell104s1,
  ShortT0Group5.cell106s0,
  ShortT0Group5.cell106s1]

private def part0_11 : Checked 189 214 8 where
  rows := part0_11Rows
  size := rfl
  nodup := by
    change ([189, 194, 196, 200, 202, 209, 212, 213] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([189, 194, 196, 200, 202, 209, 212, 213] : List ℕ), 189 ≤ k ∧ k < 214
    apply within_of_all
    decide

private def part0_12Rows : List Cell := [
  ShortT0Group5.cell107s0,
  ShortT0Group5.cell107s1,
  ShortT0Group5.cell113s1,
  ShortT0Group5.cell114s1,
  ShortT0Group5.cell116s1,
  ShortT0Group5.cell117s1,
  ShortT0Group5.cell119s0,
  ShortT0Group5.cell119s1]

private def part0_12 : Checked 214 240 8 where
  rows := part0_12Rows
  size := rfl
  nodup := by
    change ([214, 215, 227, 229, 233, 235, 238, 239] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([214, 215, 227, 229, 233, 235, 238, 239] : List ℕ), 214 ≤ k ∧ k < 240
    apply within_of_all
    decide

private def part0_13Rows : List Cell := [
  ShortT0Group5.cell120s0,
  ShortT0Group5.cell120s1]

private def part0_13 : Checked 240 242 2 where
  rows := part0_13Rows
  size := rfl
  nodup := by
    change ([240, 241] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([240, 241] : List ℕ), 240 ≤ k ∧ k < 242
    apply within_of_all
    decide

private def block0LLR : Checked 10 41 16 :=
  join part0_01 part0_02 (by decide) (by decide)

private def block0LL : Checked 0 41 24 :=
  join part0_00 block0LLR (by decide) (by decide)

private def block0LRL : Checked 41 71 16 :=
  join part0_03 part0_04 (by decide) (by decide)

private def block0LRR : Checked 71 136 16 :=
  join part0_05 part0_06 (by decide) (by decide)

private def block0LR : Checked 41 136 32 :=
  join block0LRL block0LRR (by decide) (by decide)

private def block0L : Checked 0 136 56 :=
  join block0LL block0LR (by decide) (by decide)

private def block0RLR : Checked 158 178 16 :=
  join part0_08 part0_09 (by decide) (by decide)

private def block0RL : Checked 136 178 24 :=
  join part0_07 block0RLR (by decide) (by decide)

private def block0RRL : Checked 178 214 16 :=
  join part0_10 part0_11 (by decide) (by decide)

private def block0RRR : Checked 214 242 10 :=
  join part0_12 part0_13 (by decide) (by decide)

private def block0RR : Checked 178 242 26 :=
  join block0RRL block0RRR (by decide) (by decide)

private def block0R : Checked 136 242 50 :=
  join block0RL block0RR (by decide) (by decide)

private def block0 : Checked 0 242 106 :=
  join block0L block0R (by decide) (by decide)

def batch0 : List Cell := block0.rows

private def part1_00Rows : List Cell := [
  ShortT1Group0.cell0s0,
  ShortT1Group0.cell1s0,
  ShortT1Group0.cell1s1,
  ShortT1Group0.cell2s0,
  ShortT1Group0.cell2s1,
  ShortT1Group0.cell3s0,
  ShortT1Group0.cell3s1,
  ShortT1Group0.cell4s0]

private def part1_00 : Checked 242 251 8 where
  rows := part1_00Rows
  size := rfl
  nodup := by
    change ([242, 244, 245, 246, 247, 248, 249, 250] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([242, 244, 245, 246, 247, 248, 249, 250] : List ℕ), 242 ≤ k ∧ k < 251
    apply within_of_all
    decide

private def part1_01Rows : List Cell := [
  ShortT1Group0.cell4s1,
  ShortT1Group0.cell5s0,
  ShortT1Group0.cell5s1,
  ShortT1Group0.cell6s0,
  ShortT1Group0.cell6s1,
  ShortT1Group0.cell7s0,
  ShortT1Group0.cell7s1,
  ShortT1Group0.cell8s0]

private def part1_01 : Checked 251 259 8 where
  rows := part1_01Rows
  size := rfl
  nodup := by
    change ([251, 252, 253, 254, 255, 256, 257, 258] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([251, 252, 253, 254, 255, 256, 257, 258] : List ℕ), 251 ≤ k ∧ k < 259
    apply within_of_all
    decide

private def part1_02Rows : List Cell := [
  ShortT1Group0.cell8s1,
  ShortT1Group0.cell9s0,
  ShortT1Group0.cell10s0,
  ShortT1Group0.cell10s1,
  ShortT1Group0.cell11s0,
  ShortT1Group0.cell11s1,
  ShortT1Group0.cell12s1,
  ShortT1Group0.cell13s1]

private def part1_02 : Checked 259 271 8 where
  rows := part1_02Rows
  size := rfl
  nodup := by
    change ([259, 260, 262, 263, 264, 265, 267, 269] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([259, 260, 262, 263, 264, 265, 267, 269] : List ℕ), 259 ≤ k ∧ k < 271
    apply within_of_all
    decide

private def part1_03Rows : List Cell := [
  ShortT1Group0.cell14s1,
  ShortT1Group0.cell15s0,
  ShortT1Group0.cell16s0,
  ShortT1Group0.cell16s1,
  ShortT1Group0.cell17s0,
  ShortT1Group0.cell17s1,
  ShortT1Group0.cell18s0,
  ShortT1Group0.cell19s0]

private def part1_03 : Checked 271 281 8 where
  rows := part1_03Rows
  size := rfl
  nodup := by
    change ([271, 272, 274, 275, 276, 277, 278, 280] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([271, 272, 274, 275, 276, 277, 278, 280] : List ℕ), 271 ≤ k ∧ k < 281
    apply within_of_all
    decide

private def part1_04Rows : List Cell := [
  ShortT1Group0.cell19s1,
  ShortT1Group1.cell20s0,
  ShortT1Group1.cell20s1,
  ShortT1Group1.cell21s0,
  ShortT1Group1.cell21s1,
  ShortT1Group1.cell22s1,
  ShortT1Group1.cell23s1,
  ShortT1Group1.cell24s0]

private def part1_04 : Checked 281 292 8 where
  rows := part1_04Rows
  size := rfl
  nodup := by
    change ([281, 282, 283, 284, 285, 287, 289, 290] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([281, 282, 283, 284, 285, 287, 289, 290] : List ℕ), 281 ≤ k ∧ k < 292
    apply within_of_all
    decide

private def part1_05Rows : List Cell := [
  ShortT1Group1.cell25s0,
  ShortT1Group1.cell25s1,
  ShortT1Group1.cell26s0,
  ShortT1Group1.cell26s1,
  ShortT1Group1.cell27s0,
  ShortT1Group1.cell27s1,
  ShortT1Group1.cell28s0,
  ShortT1Group1.cell28s1]

private def part1_05 : Checked 292 300 8 where
  rows := part1_05Rows
  size := rfl
  nodup := by
    change ([292, 293, 294, 295, 296, 297, 298, 299] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([292, 293, 294, 295, 296, 297, 298, 299] : List ℕ), 292 ≤ k ∧ k < 300
    apply within_of_all
    decide

private def part1_06Rows : List Cell := [
  ShortT1Group1.cell29s0,
  ShortT1Group1.cell29s1,
  ShortT1Group1.cell30s1,
  ShortT1Group1.cell31s0,
  ShortT1Group1.cell32s0,
  ShortT1Group1.cell32s1,
  ShortT1Group1.cell33s0,
  ShortT1Group1.cell33s1]

private def part1_06 : Checked 300 310 8 where
  rows := part1_06Rows
  size := rfl
  nodup := by
    change ([300, 301, 303, 304, 306, 307, 308, 309] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([300, 301, 303, 304, 306, 307, 308, 309] : List ℕ), 300 ≤ k ∧ k < 310
    apply within_of_all
    decide

private def part1_07Rows : List Cell := [
  ShortT1Group1.cell34s0,
  ShortT1Group1.cell34s1,
  ShortT1Group1.cell35s0,
  ShortT1Group1.cell35s1,
  ShortT1Group1.cell36s1,
  ShortT1Group1.cell37s0,
  ShortT1Group1.cell38s0,
  ShortT1Group1.cell38s1]

private def part1_07 : Checked 310 320 8 where
  rows := part1_07Rows
  size := rfl
  nodup := by
    change ([310, 311, 312, 313, 315, 316, 318, 319] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([310, 311, 312, 313, 315, 316, 318, 319] : List ℕ), 310 ≤ k ∧ k < 320
    apply within_of_all
    decide

private def part1_08Rows : List Cell := [
  ShortT1Group1.cell39s0,
  ShortT1Group2.cell40s0,
  ShortT1Group2.cell40s1,
  ShortT1Group2.cell41s0,
  ShortT1Group2.cell41s1,
  ShortT1Group2.cell42s0,
  ShortT1Group2.cell42s1,
  ShortT1Group2.cell43s0]

private def part1_08 : Checked 320 329 8 where
  rows := part1_08Rows
  size := rfl
  nodup := by
    change ([320, 322, 323, 324, 325, 326, 327, 328] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([320, 322, 323, 324, 325, 326, 327, 328] : List ℕ), 320 ≤ k ∧ k < 329
    apply within_of_all
    decide

private def part1_09Rows : List Cell := [
  ShortT1Group2.cell43s1,
  ShortT1Group2.cell44s0,
  ShortT1Group2.cell45s0,
  ShortT1Group2.cell46s0,
  ShortT1Group2.cell49s0,
  ShortT1Group2.cell50s0,
  ShortT1Group2.cell50s1,
  ShortT1Group2.cell51s0]

private def part1_09 : Checked 329 345 8 where
  rows := part1_09Rows
  size := rfl
  nodup := by
    change ([329, 330, 332, 334, 340, 342, 343, 344] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([329, 330, 332, 334, 340, 342, 343, 344] : List ℕ), 329 ≤ k ∧ k < 345
    apply within_of_all
    decide

private def part1_10Rows : List Cell := [
  ShortT1Group2.cell51s1,
  ShortT1Group2.cell52s0,
  ShortT1Group2.cell52s1,
  ShortT1Group2.cell53s0,
  ShortT1Group2.cell53s1,
  ShortT1Group2.cell58s0,
  ShortT1Group2.cell59s0,
  ShortT1Group3.cell62s0]

private def part1_10 : Checked 345 369 8 where
  rows := part1_10Rows
  size := rfl
  nodup := by
    change ([345, 346, 347, 348, 349, 358, 360, 366] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([345, 346, 347, 348, 349, 358, 360, 366] : List ℕ), 345 ≤ k ∧ k < 369
    apply within_of_all
    decide

private def part1_11Rows : List Cell := [
  ShortT1Group3.cell63s1,
  ShortT1Group3.cell64s0,
  ShortT1Group3.cell65s0,
  ShortT1Group3.cell65s1,
  ShortT1Group3.cell68s0,
  ShortT1Group3.cell69s0,
  ShortT1Group3.cell70s0,
  ShortT1Group3.cell71s0]

private def part1_11 : Checked 369 386 8 where
  rows := part1_11Rows
  size := rfl
  nodup := by
    change ([369, 370, 372, 373, 378, 380, 382, 384] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([369, 370, 372, 373, 378, 380, 382, 384] : List ℕ), 369 ≤ k ∧ k < 386
    apply within_of_all
    decide

private def part1_12Rows : List Cell := [
  ShortT1Group3.cell72s0,
  ShortT1Group3.cell73s1,
  ShortT1Group3.cell74s0,
  ShortT1Group3.cell75s0,
  ShortT1Group3.cell76s0,
  ShortT1Group3.cell76s1,
  ShortT1Group3.cell77s0,
  ShortT1Group3.cell77s1]

private def part1_12 : Checked 386 398 8 where
  rows := part1_12Rows
  size := rfl
  nodup := by
    change ([386, 389, 390, 392, 394, 395, 396, 397] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([386, 389, 390, 392, 394, 395, 396, 397] : List ℕ), 386 ≤ k ∧ k < 398
    apply within_of_all
    decide

private def part1_13Rows : List Cell := [
  ShortT1Group3.cell78s0,
  ShortT1Group3.cell78s1,
  ShortT1Group3.cell79s0,
  ShortT1Group3.cell79s1,
  ShortT1Group4.cell80s0,
  ShortT1Group4.cell80s1,
  ShortT1Group4.cell81s0,
  ShortT1Group4.cell81s1]

private def part1_13 : Checked 398 406 8 where
  rows := part1_13Rows
  size := rfl
  nodup := by
    change ([398, 399, 400, 401, 402, 403, 404, 405] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([398, 399, 400, 401, 402, 403, 404, 405] : List ℕ), 398 ≤ k ∧ k < 406
    apply within_of_all
    decide

private def part1_14Rows : List Cell := [
  ShortT1Group4.cell82s0,
  ShortT1Group4.cell82s1,
  ShortT1Group4.cell83s0,
  ShortT1Group4.cell83s1,
  ShortT1Group4.cell84s0,
  ShortT1Group4.cell84s1,
  ShortT1Group4.cell85s0,
  ShortT1Group4.cell85s1]

private def part1_14 : Checked 406 414 8 where
  rows := part1_14Rows
  size := rfl
  nodup := by
    change ([406, 407, 408, 409, 410, 411, 412, 413] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([406, 407, 408, 409, 410, 411, 412, 413] : List ℕ), 406 ≤ k ∧ k < 414
    apply within_of_all
    decide

private def part1_15Rows : List Cell := [
  ShortT1Group4.cell86s0,
  ShortT1Group4.cell87s0,
  ShortT1Group4.cell87s1,
  ShortT1Group4.cell88s0,
  ShortT1Group4.cell88s1,
  ShortT1Group4.cell89s0,
  ShortT1Group4.cell89s1,
  ShortT1Group4.cell90s0]

private def part1_15 : Checked 414 423 8 where
  rows := part1_15Rows
  size := rfl
  nodup := by
    change ([414, 416, 417, 418, 419, 420, 421, 422] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([414, 416, 417, 418, 419, 420, 421, 422] : List ℕ), 414 ≤ k ∧ k < 423
    apply within_of_all
    decide

private def part1_16Rows : List Cell := [
  ShortT1Group4.cell90s1,
  ShortT1Group4.cell91s0,
  ShortT1Group4.cell91s1,
  ShortT1Group4.cell92s0,
  ShortT1Group4.cell92s1,
  ShortT1Group4.cell93s0,
  ShortT1Group4.cell93s1,
  ShortT1Group4.cell94s0]

private def part1_16 : Checked 423 431 8 where
  rows := part1_16Rows
  size := rfl
  nodup := by
    change ([423, 424, 425, 426, 427, 428, 429, 430] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([423, 424, 425, 426, 427, 428, 429, 430] : List ℕ), 423 ≤ k ∧ k < 431
    apply within_of_all
    decide

private def part1_17Rows : List Cell := [
  ShortT1Group4.cell94s1,
  ShortT1Group4.cell96s0,
  ShortT1Group4.cell97s1,
  ShortT1Group4.cell98s1,
  ShortT1Group4.cell99s0,
  ShortT1Group5.cell100s0,
  ShortT1Group5.cell100s1,
  ShortT1Group5.cell101s0]

private def part1_17 : Checked 431 445 8 where
  rows := part1_17Rows
  size := rfl
  nodup := by
    change ([431, 434, 437, 439, 440, 442, 443, 444] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([431, 434, 437, 439, 440, 442, 443, 444] : List ℕ), 431 ≤ k ∧ k < 445
    apply within_of_all
    decide

private def part1_18Rows : List Cell := [
  ShortT1Group5.cell101s1,
  ShortT1Group5.cell102s1,
  ShortT1Group5.cell103s1,
  ShortT1Group5.cell104s1,
  ShortT1Group5.cell105s1,
  ShortT1Group5.cell106s0,
  ShortT1Group5.cell106s1,
  ShortT1Group5.cell107s0]

private def part1_18 : Checked 445 457 8 where
  rows := part1_18Rows
  size := rfl
  nodup := by
    change ([445, 447, 449, 451, 453, 454, 455, 456] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([445, 447, 449, 451, 453, 454, 455, 456] : List ℕ), 445 ≤ k ∧ k < 457
    apply within_of_all
    decide

private def part1_19Rows : List Cell := [
  ShortT1Group5.cell107s1,
  ShortT1Group5.cell108s0,
  ShortT1Group5.cell110s1,
  ShortT1Group5.cell111s1,
  ShortT1Group5.cell112s0,
  ShortT1Group5.cell113s0,
  ShortT1Group5.cell113s1,
  ShortT1Group5.cell114s0]

private def part1_19 : Checked 457 471 8 where
  rows := part1_19Rows
  size := rfl
  nodup := by
    change ([457, 458, 463, 465, 466, 468, 469, 470] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([457, 458, 463, 465, 466, 468, 469, 470] : List ℕ), 457 ≤ k ∧ k < 471
    apply within_of_all
    decide

private def part1_20Rows : List Cell := [
  ShortT1Group5.cell114s1,
  ShortT1Group5.cell115s0,
  ShortT1Group5.cell116s0,
  ShortT1Group5.cell116s1,
  ShortT1Group5.cell117s0,
  ShortT1Group5.cell117s1,
  ShortT1Group5.cell118s0,
  ShortT1Group5.cell119s0]

private def part1_20 : Checked 471 481 8 where
  rows := part1_20Rows
  size := rfl
  nodup := by
    change ([471, 472, 474, 475, 476, 477, 478, 480] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([471, 472, 474, 475, 476, 477, 478, 480] : List ℕ), 471 ≤ k ∧ k < 481
    apply within_of_all
    decide

private def part1_21Rows : List Cell := [
  ShortT1Group5.cell119s1,
  ShortT1Group5.cell120s0,
  ShortT1Group5.cell120s1]

private def part1_21 : Checked 481 484 3 where
  rows := part1_21Rows
  size := rfl
  nodup := by
    change ([481, 482, 483] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([481, 482, 483] : List ℕ), 481 ≤ k ∧ k < 484
    apply within_of_all
    decide

private def block1LLL : Checked 242 259 16 :=
  join part1_00 part1_01 (by decide) (by decide)

private def block1LLRR : Checked 271 292 16 :=
  join part1_03 part1_04 (by decide) (by decide)

private def block1LLR : Checked 259 292 24 :=
  join part1_02 block1LLRR (by decide) (by decide)

private def block1LL : Checked 242 292 40 :=
  join block1LLL block1LLR (by decide) (by decide)

private def block1LRLR : Checked 300 320 16 :=
  join part1_06 part1_07 (by decide) (by decide)

private def block1LRL : Checked 292 320 24 :=
  join part1_05 block1LRLR (by decide) (by decide)

private def block1LRRR : Checked 329 369 16 :=
  join part1_09 part1_10 (by decide) (by decide)

private def block1LRR : Checked 320 369 24 :=
  join part1_08 block1LRRR (by decide) (by decide)

private def block1LR : Checked 292 369 48 :=
  join block1LRL block1LRR (by decide) (by decide)

private def block1L : Checked 242 369 88 :=
  join block1LL block1LR (by decide) (by decide)

private def block1RLL : Checked 369 398 16 :=
  join part1_11 part1_12 (by decide) (by decide)

private def block1RLRR : Checked 406 423 16 :=
  join part1_14 part1_15 (by decide) (by decide)

private def block1RLR : Checked 398 423 24 :=
  join part1_13 block1RLRR (by decide) (by decide)

private def block1RL : Checked 369 423 40 :=
  join block1RLL block1RLR (by decide) (by decide)

private def block1RRLR : Checked 431 457 16 :=
  join part1_17 part1_18 (by decide) (by decide)

private def block1RRL : Checked 423 457 24 :=
  join part1_16 block1RRLR (by decide) (by decide)

private def block1RRRR : Checked 471 484 11 :=
  join part1_20 part1_21 (by decide) (by decide)

private def block1RRR : Checked 457 484 19 :=
  join part1_19 block1RRRR (by decide) (by decide)

private def block1RR : Checked 423 484 43 :=
  join block1RRL block1RRR (by decide) (by decide)

private def block1R : Checked 369 484 83 :=
  join block1RL block1RR (by decide) (by decide)

private def block1 : Checked 242 484 171 :=
  join block1L block1R (by decide) (by decide)

def batch1 : List Cell := block1.rows

private def part2_00Rows : List Cell := [
  ShortT2Group0.cell0s0,
  ShortT2Group0.cell1s0,
  ShortT2Group0.cell1s1,
  ShortT2Group0.cell2s0,
  ShortT2Group0.cell2s1,
  ShortT2Group0.cell3s0,
  ShortT2Group0.cell3s1,
  ShortT2Group0.cell4s0]

private def part2_00 : Checked 484 493 8 where
  rows := part2_00Rows
  size := rfl
  nodup := by
    change ([484, 486, 487, 488, 489, 490, 491, 492] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([484, 486, 487, 488, 489, 490, 491, 492] : List ℕ), 484 ≤ k ∧ k < 493
    apply within_of_all
    decide

private def part2_01Rows : List Cell := [
  ShortT2Group0.cell4s1,
  ShortT2Group0.cell5s0,
  ShortT2Group0.cell5s1,
  ShortT2Group0.cell6s0,
  ShortT2Group0.cell6s1,
  ShortT2Group0.cell7s0,
  ShortT2Group0.cell7s1,
  ShortT2Group0.cell8s0]

private def part2_01 : Checked 493 501 8 where
  rows := part2_01Rows
  size := rfl
  nodup := by
    change ([493, 494, 495, 496, 497, 498, 499, 500] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([493, 494, 495, 496, 497, 498, 499, 500] : List ℕ), 493 ≤ k ∧ k < 501
    apply within_of_all
    decide

private def part2_02Rows : List Cell := [
  ShortT2Group0.cell8s1,
  ShortT2Group0.cell9s0,
  ShortT2Group0.cell10s0,
  ShortT2Group0.cell10s1,
  ShortT2Group0.cell11s0,
  ShortT2Group0.cell11s1,
  ShortT2Group0.cell12s0,
  ShortT2Group0.cell12s1]

private def part2_02 : Checked 501 510 8 where
  rows := part2_02Rows
  size := rfl
  nodup := by
    change ([501, 502, 504, 505, 506, 507, 508, 509] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([501, 502, 504, 505, 506, 507, 508, 509] : List ℕ), 501 ≤ k ∧ k < 510
    apply within_of_all
    decide

private def part2_03Rows : List Cell := [
  ShortT2Group0.cell13s0,
  ShortT2Group0.cell13s1,
  ShortT2Group0.cell14s0,
  ShortT2Group0.cell14s1,
  ShortT2Group0.cell15s0,
  ShortT2Group0.cell16s0,
  ShortT2Group0.cell16s1,
  ShortT2Group0.cell17s0]

private def part2_03 : Checked 510 519 8 where
  rows := part2_03Rows
  size := rfl
  nodup := by
    change ([510, 511, 512, 513, 514, 516, 517, 518] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([510, 511, 512, 513, 514, 516, 517, 518] : List ℕ), 510 ≤ k ∧ k < 519
    apply within_of_all
    decide

private def part2_04Rows : List Cell := [
  ShortT2Group0.cell17s1,
  ShortT2Group0.cell18s0,
  ShortT2Group0.cell19s0,
  ShortT2Group0.cell19s1,
  ShortT2Group1.cell20s0,
  ShortT2Group1.cell20s1,
  ShortT2Group1.cell21s0,
  ShortT2Group1.cell21s1]

private def part2_04 : Checked 519 528 8 where
  rows := part2_04Rows
  size := rfl
  nodup := by
    change ([519, 520, 522, 523, 524, 525, 526, 527] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([519, 520, 522, 523, 524, 525, 526, 527] : List ℕ), 519 ≤ k ∧ k < 528
    apply within_of_all
    decide

private def part2_05Rows : List Cell := [
  ShortT2Group1.cell22s0,
  ShortT2Group1.cell22s1,
  ShortT2Group1.cell23s0,
  ShortT2Group1.cell23s1,
  ShortT2Group1.cell24s0,
  ShortT2Group1.cell25s0,
  ShortT2Group1.cell25s1,
  ShortT2Group1.cell26s0]

private def part2_05 : Checked 528 537 8 where
  rows := part2_05Rows
  size := rfl
  nodup := by
    change ([528, 529, 530, 531, 532, 534, 535, 536] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([528, 529, 530, 531, 532, 534, 535, 536] : List ℕ), 528 ≤ k ∧ k < 537
    apply within_of_all
    decide

private def part2_06Rows : List Cell := [
  ShortT2Group1.cell26s1,
  ShortT2Group1.cell27s0,
  ShortT2Group1.cell27s1,
  ShortT2Group1.cell28s0,
  ShortT2Group1.cell28s1,
  ShortT2Group1.cell29s0,
  ShortT2Group1.cell29s1,
  ShortT2Group1.cell31s0]

private def part2_06 : Checked 537 548 8 where
  rows := part2_06Rows
  size := rfl
  nodup := by
    change ([537, 538, 539, 540, 541, 542, 543, 546] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([537, 538, 539, 540, 541, 542, 543, 546] : List ℕ), 537 ≤ k ∧ k < 548
    apply within_of_all
    decide

private def part2_07Rows : List Cell := [
  ShortT2Group1.cell32s0,
  ShortT2Group1.cell32s1,
  ShortT2Group1.cell33s0,
  ShortT2Group1.cell33s1,
  ShortT2Group1.cell34s0,
  ShortT2Group1.cell34s1,
  ShortT2Group1.cell35s0,
  ShortT2Group1.cell35s1]

private def part2_07 : Checked 548 560 8 where
  rows := part2_07Rows
  size := rfl
  nodup := by
    change ([548, 549, 550, 551, 552, 553, 554, 555] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([548, 549, 550, 551, 552, 553, 554, 555] : List ℕ), 548 ≤ k ∧ k < 560
    apply within_of_all
    decide

private def part2_08Rows : List Cell := [
  ShortT2Group1.cell38s0,
  ShortT2Group1.cell38s1,
  ShortT2Group2.cell40s0,
  ShortT2Group2.cell40s1,
  ShortT2Group2.cell41s0,
  ShortT2Group2.cell41s1,
  ShortT2Group2.cell42s0,
  ShortT2Group2.cell42s1]

private def part2_08 : Checked 560 570 8 where
  rows := part2_08Rows
  size := rfl
  nodup := by
    change ([560, 561, 564, 565, 566, 567, 568, 569] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([560, 561, 564, 565, 566, 567, 568, 569] : List ℕ), 560 ≤ k ∧ k < 570
    apply within_of_all
    decide

private def part2_09Rows : List Cell := [
  ShortT2Group2.cell43s0,
  ShortT2Group2.cell43s1,
  ShortT2Group2.cell44s0,
  ShortT2Group2.cell45s0,
  ShortT2Group2.cell45s1,
  ShortT2Group2.cell46s0,
  ShortT2Group2.cell46s1,
  ShortT2Group2.cell50s0]

private def part2_09 : Checked 570 585 8 where
  rows := part2_09Rows
  size := rfl
  nodup := by
    change ([570, 571, 572, 574, 575, 576, 577, 584] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([570, 571, 572, 574, 575, 576, 577, 584] : List ℕ), 570 ≤ k ∧ k < 585
    apply within_of_all
    decide

private def part2_10Rows : List Cell := [
  ShortT2Group2.cell50s1,
  ShortT2Group2.cell51s0,
  ShortT2Group2.cell51s1,
  ShortT2Group2.cell52s0,
  ShortT2Group2.cell52s1,
  ShortT2Group2.cell53s0,
  ShortT2Group2.cell53s1,
  ShortT2Group2.cell56s0]

private def part2_10 : Checked 585 598 8 where
  rows := part2_10Rows
  size := rfl
  nodup := by
    change ([585, 586, 587, 588, 589, 590, 591, 596] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([585, 586, 587, 588, 589, 590, 591, 596] : List ℕ), 585 ≤ k ∧ k < 598
    apply within_of_all
    decide

private def part2_11Rows : List Cell := [
  ShortT2Group2.cell57s0,
  ShortT2Group2.cell58s0,
  ShortT2Group2.cell59s0,
  ShortT2Group3.cell61s1,
  ShortT2Group3.cell62s0,
  ShortT2Group3.cell63s0,
  ShortT2Group3.cell63s1,
  ShortT2Group3.cell64s0]

private def part2_11 : Checked 598 614 8 where
  rows := part2_11Rows
  size := rfl
  nodup := by
    change ([598, 600, 602, 607, 608, 610, 611, 612] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([598, 600, 602, 607, 608, 610, 611, 612] : List ℕ), 598 ≤ k ∧ k < 614
    apply within_of_all
    decide

private def part2_12Rows : List Cell := [
  ShortT2Group3.cell65s0,
  ShortT2Group3.cell65s1,
  ShortT2Group3.cell68s0,
  ShortT2Group3.cell69s0,
  ShortT2Group3.cell69s1,
  ShortT2Group3.cell71s0,
  ShortT2Group3.cell71s1,
  ShortT2Group3.cell72s0]

private def part2_12 : Checked 614 629 8 where
  rows := part2_12Rows
  size := rfl
  nodup := by
    change ([614, 615, 620, 622, 623, 626, 627, 628] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([614, 615, 620, 622, 623, 626, 627, 628] : List ℕ), 614 ≤ k ∧ k < 629
    apply within_of_all
    decide

private def part2_13Rows : List Cell := [
  ShortT2Group3.cell72s1,
  ShortT2Group3.cell73s1,
  ShortT2Group3.cell76s0,
  ShortT2Group3.cell76s1,
  ShortT2Group3.cell77s0,
  ShortT2Group3.cell77s1,
  ShortT2Group3.cell78s0,
  ShortT2Group3.cell78s1]

private def part2_13 : Checked 629 642 8 where
  rows := part2_13Rows
  size := rfl
  nodup := by
    change ([629, 631, 636, 637, 638, 639, 640, 641] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([629, 631, 636, 637, 638, 639, 640, 641] : List ℕ), 629 ≤ k ∧ k < 642
    apply within_of_all
    decide

private def part2_14Rows : List Cell := [
  ShortT2Group3.cell79s0,
  ShortT2Group3.cell79s1,
  ShortT2Group4.cell80s0,
  ShortT2Group4.cell80s1,
  ShortT2Group4.cell81s0,
  ShortT2Group4.cell81s1,
  ShortT2Group4.cell82s0,
  ShortT2Group4.cell82s1]

private def part2_14 : Checked 642 650 8 where
  rows := part2_14Rows
  size := rfl
  nodup := by
    change ([642, 643, 644, 645, 646, 647, 648, 649] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([642, 643, 644, 645, 646, 647, 648, 649] : List ℕ), 642 ≤ k ∧ k < 650
    apply within_of_all
    decide

private def part2_15Rows : List Cell := [
  ShortT2Group4.cell83s0,
  ShortT2Group4.cell83s1,
  ShortT2Group4.cell84s0,
  ShortT2Group4.cell84s1,
  ShortT2Group4.cell85s0,
  ShortT2Group4.cell85s1,
  ShortT2Group4.cell86s0,
  ShortT2Group4.cell87s0]

private def part2_15 : Checked 650 659 8 where
  rows := part2_15Rows
  size := rfl
  nodup := by
    change ([650, 651, 652, 653, 654, 655, 656, 658] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([650, 651, 652, 653, 654, 655, 656, 658] : List ℕ), 650 ≤ k ∧ k < 659
    apply within_of_all
    decide

private def part2_16Rows : List Cell := [
  ShortT2Group4.cell87s1,
  ShortT2Group4.cell88s0,
  ShortT2Group4.cell88s1,
  ShortT2Group4.cell89s0,
  ShortT2Group4.cell89s1,
  ShortT2Group4.cell90s0,
  ShortT2Group4.cell90s1,
  ShortT2Group4.cell91s0]

private def part2_16 : Checked 659 667 8 where
  rows := part2_16Rows
  size := rfl
  nodup := by
    change ([659, 660, 661, 662, 663, 664, 665, 666] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([659, 660, 661, 662, 663, 664, 665, 666] : List ℕ), 659 ≤ k ∧ k < 667
    apply within_of_all
    decide

private def part2_17Rows : List Cell := [
  ShortT2Group4.cell91s1,
  ShortT2Group4.cell92s0,
  ShortT2Group4.cell92s1,
  ShortT2Group4.cell93s0,
  ShortT2Group4.cell93s1,
  ShortT2Group4.cell94s0,
  ShortT2Group4.cell94s1,
  ShortT2Group4.cell97s0]

private def part2_17 : Checked 667 679 8 where
  rows := part2_17Rows
  size := rfl
  nodup := by
    change ([667, 668, 669, 670, 671, 672, 673, 678] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([667, 668, 669, 670, 671, 672, 673, 678] : List ℕ), 667 ≤ k ∧ k < 679
    apply within_of_all
    decide

private def part2_18Rows : List Cell := [
  ShortT2Group4.cell97s1,
  ShortT2Group4.cell98s0,
  ShortT2Group4.cell98s1,
  ShortT2Group5.cell100s0,
  ShortT2Group5.cell100s1,
  ShortT2Group5.cell101s0,
  ShortT2Group5.cell101s1,
  ShortT2Group5.cell103s0]

private def part2_18 : Checked 679 691 8 where
  rows := part2_18Rows
  size := rfl
  nodup := by
    change ([679, 680, 681, 684, 685, 686, 687, 690] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([679, 680, 681, 684, 685, 686, 687, 690] : List ℕ), 679 ≤ k ∧ k < 691
    apply within_of_all
    decide

private def part2_19Rows : List Cell := [
  ShortT2Group5.cell103s1,
  ShortT2Group5.cell104s0,
  ShortT2Group5.cell104s1,
  ShortT2Group5.cell105s0,
  ShortT2Group5.cell105s1,
  ShortT2Group5.cell106s0,
  ShortT2Group5.cell106s1,
  ShortT2Group5.cell107s0]

private def part2_19 : Checked 691 699 8 where
  rows := part2_19Rows
  size := rfl
  nodup := by
    change ([691, 692, 693, 694, 695, 696, 697, 698] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([691, 692, 693, 694, 695, 696, 697, 698] : List ℕ), 691 ≤ k ∧ k < 699
    apply within_of_all
    decide

private def part2_20Rows : List Cell := [
  ShortT2Group5.cell107s1,
  ShortT2Group5.cell109s0,
  ShortT2Group5.cell110s0,
  ShortT2Group5.cell110s1,
  ShortT2Group5.cell111s0,
  ShortT2Group5.cell111s1,
  ShortT2Group5.cell112s0,
  ShortT2Group5.cell113s0]

private def part2_20 : Checked 699 711 8 where
  rows := part2_20Rows
  size := rfl
  nodup := by
    change ([699, 702, 704, 705, 706, 707, 708, 710] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([699, 702, 704, 705, 706, 707, 708, 710] : List ℕ), 699 ≤ k ∧ k < 711
    apply within_of_all
    decide

private def part2_21Rows : List Cell := [
  ShortT2Group5.cell113s1,
  ShortT2Group5.cell114s0,
  ShortT2Group5.cell114s1,
  ShortT2Group5.cell115s0,
  ShortT2Group5.cell116s0,
  ShortT2Group5.cell116s1,
  ShortT2Group5.cell117s0,
  ShortT2Group5.cell117s1]

private def part2_21 : Checked 711 720 8 where
  rows := part2_21Rows
  size := rfl
  nodup := by
    change ([711, 712, 713, 714, 716, 717, 718, 719] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([711, 712, 713, 714, 716, 717, 718, 719] : List ℕ), 711 ≤ k ∧ k < 720
    apply within_of_all
    decide

private def part2_22Rows : List Cell := [
  ShortT2Group5.cell118s0,
  ShortT2Group5.cell119s0,
  ShortT2Group5.cell119s1,
  ShortT2Group5.cell120s0,
  ShortT2Group5.cell120s1]

private def part2_22 : Checked 720 726 5 where
  rows := part2_22Rows
  size := rfl
  nodup := by
    change ([720, 722, 723, 724, 725] : List ℕ).Nodup
    decide
  within := by
    change ∀ k ∈ ([720, 722, 723, 724, 725] : List ℕ), 720 ≤ k ∧ k < 726
    apply within_of_all
    decide

private def block2LLL : Checked 484 501 16 :=
  join part2_00 part2_01 (by decide) (by decide)

private def block2LLRR : Checked 510 528 16 :=
  join part2_03 part2_04 (by decide) (by decide)

private def block2LLR : Checked 501 528 24 :=
  join part2_02 block2LLRR (by decide) (by decide)

private def block2LL : Checked 484 528 40 :=
  join block2LLL block2LLR (by decide) (by decide)

private def block2LRLR : Checked 537 560 16 :=
  join part2_06 part2_07 (by decide) (by decide)

private def block2LRL : Checked 528 560 24 :=
  join part2_05 block2LRLR (by decide) (by decide)

private def block2LRRR : Checked 570 598 16 :=
  join part2_09 part2_10 (by decide) (by decide)

private def block2LRR : Checked 560 598 24 :=
  join part2_08 block2LRRR (by decide) (by decide)

private def block2LR : Checked 528 598 48 :=
  join block2LRL block2LRR (by decide) (by decide)

private def block2L : Checked 484 598 88 :=
  join block2LL block2LR (by decide) (by decide)

private def block2RLLR : Checked 614 642 16 :=
  join part2_12 part2_13 (by decide) (by decide)

private def block2RLL : Checked 598 642 24 :=
  join part2_11 block2RLLR (by decide) (by decide)

private def block2RLRR : Checked 650 667 16 :=
  join part2_15 part2_16 (by decide) (by decide)

private def block2RLR : Checked 642 667 24 :=
  join part2_14 block2RLRR (by decide) (by decide)

private def block2RL : Checked 598 667 48 :=
  join block2RLL block2RLR (by decide) (by decide)

private def block2RRLR : Checked 679 699 16 :=
  join part2_18 part2_19 (by decide) (by decide)

private def block2RRL : Checked 667 699 24 :=
  join part2_17 block2RRLR (by decide) (by decide)

private def block2RRRR : Checked 711 726 13 :=
  join part2_21 part2_22 (by decide) (by decide)

private def block2RRR : Checked 699 726 21 :=
  join part2_20 block2RRRR (by decide) (by decide)

private def block2RR : Checked 667 726 45 :=
  join block2RRL block2RRR (by decide) (by decide)

private def block2R : Checked 598 726 93 :=
  join block2RL block2RR (by decide) (by decide)

private def block2 : Checked 484 726 181 :=
  join block2L block2R (by decide) (by decide)

def batch2 : List Cell := block2.rows

private def completeR : Checked 242 726 352 :=
  join block1 block2 (by decide) (by decide)

private def complete : Checked 0 726 458 :=
  join block0 completeR (by decide) (by decide)

def cells : List Cell := complete.rows

theorem cells_eq : cells = batch0 ++ batch1 ++ batch2 := rfl

theorem batch_leaves :
    (∀ c ∈ batch0, c.leaves.val=0) ∧ (∀ c ∈ batch1, c.leaves.val=1) ∧ (∀ c ∈ batch2, c.leaves.val=2) :=
  ⟨count_in_block (t:=0) block0, count_in_block (t:=1) block1, count_in_block (t:=2) block2⟩

theorem counts : batch0.length=106 ∧ batch1.length=171 ∧ batch2.length=181 ∧ cells.length=458 :=
  ⟨block0.size, block1.size, block2.size, complete.size⟩

theorem distinct : (cells.map code).Nodup := complete.nodup

/-- Every entry is proved on the original labelled graph and for every choice of centre. -/
theorem verified (j : Fin cells.length) (q : Equiv.Perm (Fin 3)) :
    let c := cells.get j
    let a := ForkSavings.catalogue.get c.index
    Universal (ForkSavings.Labelled (edge a.base) a.pivot a.outgoing a.leaves q c.sign c.leaves)
      (28+2*c.leaves.val) := (cells.get j).bound q

end SumnerLocal.ThreeArmBounds.Pivot.ShortWindow

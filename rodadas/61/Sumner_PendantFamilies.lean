import Sumner_PendantCoverage
import Sumner_PendantCorners06
import Sumner_PendantCorners07
import Sumner_PendantCorners08
import Sumner_PendantCorners09
import Sumner_PendantCorners16
import Sumner_PendantCorners19
import Sumner_PendantCorners20
import Sumner_PendantCorners21
import Sumner_PendantCorners24
import Sumner_PendantCorners29
import Sumner_PendantCorners54
import Sumner_PendantCorners55
import Sumner_PendantCorners59
import Sumner_PendantCorners60
import Sumner_PendantCorners61
import Sumner_PendantCorners62

namespace SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem family0 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (0 : Fin 63)).tree) (PendantCases.catalog.get (0 : Fin 63)).pivot (PendantCases.catalog.get (0 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 0 r t 0 (by change 0≤_; omega)

theorem family1 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (1 : Fin 63)).tree) (PendantCases.catalog.get (1 : Fin 63)).pivot (PendantCases.catalog.get (1 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 1 r t 0 (by change 0≤_; omega)

theorem family2 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (2 : Fin 63)).tree) (PendantCases.catalog.get (2 : Fin 63)).pivot (PendantCases.catalog.get (2 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 2 r t 0 (by change 0≤_; omega)

theorem family3 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (3 : Fin 63)).tree) (PendantCases.catalog.get (3 : Fin 63)).pivot (PendantCases.catalog.get (3 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 3 r t 0 (by change 0≤_; omega)

theorem family4 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (4 : Fin 63)).tree) (PendantCases.catalog.get (4 : Fin 63)).pivot (PendantCases.catalog.get (4 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 4 r t 0 (by change 0≤_; omega)

theorem family5 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (5 : Fin 63)).tree) (PendantCases.catalog.get (5 : Fin 63)).pivot (PendantCases.catalog.get (5 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 5 r t 0 (by change 0≤_; omega)

theorem family6 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (6 : Fin 63)).tree) (PendantCases.catalog.get (6 : Fin 63)).pivot (PendantCases.catalog.get (6 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 3≤r+2*t+0
  · exact PendantCases.at_margin 6 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) ∨ (r=2 ∧ t=0) ∨ (r=0 ∧ t=1) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners06.corner6r0t0e0 R ht (by omega)
    · exact PendantCorners06.corner6r1t0e0 R ht (by omega)
    · exact PendantCorners06.corner6r2t0e0 R ht (by omega)
    · exact PendantCorners06.corner6r0t1e0 R ht (by omega)

theorem family7 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (7 : Fin 63)).tree) (PendantCases.catalog.get (7 : Fin 63)).pivot (PendantCases.catalog.get (7 : Fin 63)).outgoing r t)
      (29+2*r+2*t+1) := by
  intro V _ R ht room
  by_cases enough : 3≤r+2*t+1
  · exact PendantCases.at_margin 7 r t 1 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners07.corner7r0t0e1 R ht (by omega)
    · exact PendantCorners07.corner7r1t0e1 R ht (by omega)

theorem family8 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (8 : Fin 63)).tree) (PendantCases.catalog.get (8 : Fin 63)).pivot (PendantCases.catalog.get (8 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 3≤r+2*t+0
  · exact PendantCases.at_margin 8 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) ∨ (r=2 ∧ t=0) ∨ (r=0 ∧ t=1) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners08.corner8r0t0e0 R ht (by omega)
    · exact PendantCorners08.corner8r1t0e0 R ht (by omega)
    · exact PendantCorners08.corner8r2t0e0 R ht (by omega)
    · exact PendantCorners08.corner8r0t1e0 R ht (by omega)

theorem family9 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (9 : Fin 63)).tree) (PendantCases.catalog.get (9 : Fin 63)).pivot (PendantCases.catalog.get (9 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 9 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners09.corner9r0t0e0 R ht (by omega)
    · exact PendantCorners09.corner9r1t0e0 R ht (by omega)

theorem family10 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (10 : Fin 63)).tree) (PendantCases.catalog.get (10 : Fin 63)).pivot (PendantCases.catalog.get (10 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 10 r t 0 (by change 0≤_; omega)

theorem family11 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (11 : Fin 63)).tree) (PendantCases.catalog.get (11 : Fin 63)).pivot (PendantCases.catalog.get (11 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 11 r t 0 (by change 0≤_; omega)

theorem family12 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (12 : Fin 63)).tree) (PendantCases.catalog.get (12 : Fin 63)).pivot (PendantCases.catalog.get (12 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 12 r t 0 (by change 0≤_; omega)

theorem family13 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (13 : Fin 63)).tree) (PendantCases.catalog.get (13 : Fin 63)).pivot (PendantCases.catalog.get (13 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 13 r t 0 (by change 0≤_; omega)

theorem family14 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (14 : Fin 63)).tree) (PendantCases.catalog.get (14 : Fin 63)).pivot (PendantCases.catalog.get (14 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 14 r t 0 (by change 0≤_; omega)

theorem family15 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (15 : Fin 63)).tree) (PendantCases.catalog.get (15 : Fin 63)).pivot (PendantCases.catalog.get (15 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 15 r t 0 (by change 0≤_; omega)

theorem family16 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (16 : Fin 63)).tree) (PendantCases.catalog.get (16 : Fin 63)).pivot (PendantCases.catalog.get (16 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 16 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners16.corner16r0t0e0 R ht (by omega)
    · exact PendantCorners16.corner16r1t0e0 R ht (by omega)

theorem family17 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (17 : Fin 63)).tree) (PendantCases.catalog.get (17 : Fin 63)).pivot (PendantCases.catalog.get (17 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 17 r t 0 (by change 0≤_; omega)

theorem family18 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (18 : Fin 63)).tree) (PendantCases.catalog.get (18 : Fin 63)).pivot (PendantCases.catalog.get (18 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 18 r t 0 (by change 0≤_; omega)

theorem family19 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (19 : Fin 63)).tree) (PendantCases.catalog.get (19 : Fin 63)).pivot (PendantCases.catalog.get (19 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 1≤r+2*t+0
  · exact PendantCases.at_margin 19 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners19.corner19r0t0e0 R ht (by omega)

theorem family20 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (20 : Fin 63)).tree) (PendantCases.catalog.get (20 : Fin 63)).pivot (PendantCases.catalog.get (20 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 20 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners20.corner20r0t0e0 R ht (by omega)
    · exact PendantCorners20.corner20r1t0e0 R ht (by omega)

theorem family21 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (21 : Fin 63)).tree) (PendantCases.catalog.get (21 : Fin 63)).pivot (PendantCases.catalog.get (21 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 3≤r+2*t+0
  · exact PendantCases.at_margin 21 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) ∨ (r=2 ∧ t=0) ∨ (r=0 ∧ t=1) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners21.corner21r0t0e0 R ht (by omega)
    · exact PendantCorners21.corner21r1t0e0 R ht (by omega)
    · exact PendantCorners21.corner21r2t0e0 R ht (by omega)
    · exact PendantCorners21.corner21r0t1e0 R ht (by omega)

theorem family22 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (22 : Fin 63)).tree) (PendantCases.catalog.get (22 : Fin 63)).pivot (PendantCases.catalog.get (22 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 22 r t 0 (by change 0≤_; omega)

theorem family23 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (23 : Fin 63)).tree) (PendantCases.catalog.get (23 : Fin 63)).pivot (PendantCases.catalog.get (23 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 23 r t 0 (by change 0≤_; omega)

theorem family24 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (24 : Fin 63)).tree) (PendantCases.catalog.get (24 : Fin 63)).pivot (PendantCases.catalog.get (24 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 1≤r+2*t+0
  · exact PendantCases.at_margin 24 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners24.corner24r0t0e0 R ht (by omega)

theorem family25 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (25 : Fin 63)).tree) (PendantCases.catalog.get (25 : Fin 63)).pivot (PendantCases.catalog.get (25 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 25 r t 0 (by change 0≤_; omega)

theorem family26 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (26 : Fin 63)).tree) (PendantCases.catalog.get (26 : Fin 63)).pivot (PendantCases.catalog.get (26 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 26 r t 0 (by change 0≤_; omega)

theorem family27 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (27 : Fin 63)).tree) (PendantCases.catalog.get (27 : Fin 63)).pivot (PendantCases.catalog.get (27 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 27 r t 0 (by change 0≤_; omega)

theorem family28 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (28 : Fin 63)).tree) (PendantCases.catalog.get (28 : Fin 63)).pivot (PendantCases.catalog.get (28 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 28 r t 0 (by change 0≤_; omega)

theorem family29 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (29 : Fin 63)).tree) (PendantCases.catalog.get (29 : Fin 63)).pivot (PendantCases.catalog.get (29 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 1≤r+2*t+0
  · exact PendantCases.at_margin 29 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners29.corner29r0t0e0 R ht (by omega)

theorem family30 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (30 : Fin 63)).tree) (PendantCases.catalog.get (30 : Fin 63)).pivot (PendantCases.catalog.get (30 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 30 r t 0 (by change 0≤_; omega)

theorem family31 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (31 : Fin 63)).tree) (PendantCases.catalog.get (31 : Fin 63)).pivot (PendantCases.catalog.get (31 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 31 r t 0 (by change 0≤_; omega)

theorem family32 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (32 : Fin 63)).tree) (PendantCases.catalog.get (32 : Fin 63)).pivot (PendantCases.catalog.get (32 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 32 r t 0 (by change 0≤_; omega)

theorem family33 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (33 : Fin 63)).tree) (PendantCases.catalog.get (33 : Fin 63)).pivot (PendantCases.catalog.get (33 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 33 r t 0 (by change 0≤_; omega)

theorem family34 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (34 : Fin 63)).tree) (PendantCases.catalog.get (34 : Fin 63)).pivot (PendantCases.catalog.get (34 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 34 r t 0 (by change 0≤_; omega)

theorem family35 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (35 : Fin 63)).tree) (PendantCases.catalog.get (35 : Fin 63)).pivot (PendantCases.catalog.get (35 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 35 r t 0 (by change 0≤_; omega)

theorem family36 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (36 : Fin 63)).tree) (PendantCases.catalog.get (36 : Fin 63)).pivot (PendantCases.catalog.get (36 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 36 r t 0 (by change 0≤_; omega)

theorem family37 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (37 : Fin 63)).tree) (PendantCases.catalog.get (37 : Fin 63)).pivot (PendantCases.catalog.get (37 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 37 r t 0 (by change 0≤_; omega)

theorem family38 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (38 : Fin 63)).tree) (PendantCases.catalog.get (38 : Fin 63)).pivot (PendantCases.catalog.get (38 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 38 r t 0 (by change 0≤_; omega)

theorem family39 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (39 : Fin 63)).tree) (PendantCases.catalog.get (39 : Fin 63)).pivot (PendantCases.catalog.get (39 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 39 r t 0 (by change 0≤_; omega)

theorem family40 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (40 : Fin 63)).tree) (PendantCases.catalog.get (40 : Fin 63)).pivot (PendantCases.catalog.get (40 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 40 r t 0 (by change 0≤_; omega)

theorem family41 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (41 : Fin 63)).tree) (PendantCases.catalog.get (41 : Fin 63)).pivot (PendantCases.catalog.get (41 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 41 r t 0 (by change 0≤_; omega)

theorem family42 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (42 : Fin 63)).tree) (PendantCases.catalog.get (42 : Fin 63)).pivot (PendantCases.catalog.get (42 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 42 r t 0 (by change 0≤_; omega)

theorem family43 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (43 : Fin 63)).tree) (PendantCases.catalog.get (43 : Fin 63)).pivot (PendantCases.catalog.get (43 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 43 r t 0 (by change 0≤_; omega)

theorem family44 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (44 : Fin 63)).tree) (PendantCases.catalog.get (44 : Fin 63)).pivot (PendantCases.catalog.get (44 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 44 r t 0 (by change 0≤_; omega)

theorem family45 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (45 : Fin 63)).tree) (PendantCases.catalog.get (45 : Fin 63)).pivot (PendantCases.catalog.get (45 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 45 r t 0 (by change 0≤_; omega)

theorem family46 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (46 : Fin 63)).tree) (PendantCases.catalog.get (46 : Fin 63)).pivot (PendantCases.catalog.get (46 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 46 r t 0 (by change 0≤_; omega)

theorem family47 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (47 : Fin 63)).tree) (PendantCases.catalog.get (47 : Fin 63)).pivot (PendantCases.catalog.get (47 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 47 r t 0 (by change 0≤_; omega)

theorem family48 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (48 : Fin 63)).tree) (PendantCases.catalog.get (48 : Fin 63)).pivot (PendantCases.catalog.get (48 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 48 r t 0 (by change 0≤_; omega)

theorem family49 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (49 : Fin 63)).tree) (PendantCases.catalog.get (49 : Fin 63)).pivot (PendantCases.catalog.get (49 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 49 r t 0 (by change 0≤_; omega)

theorem family50 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (50 : Fin 63)).tree) (PendantCases.catalog.get (50 : Fin 63)).pivot (PendantCases.catalog.get (50 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 50 r t 0 (by change 0≤_; omega)

theorem family51 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (51 : Fin 63)).tree) (PendantCases.catalog.get (51 : Fin 63)).pivot (PendantCases.catalog.get (51 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 51 r t 0 (by change 0≤_; omega)

theorem family52 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (52 : Fin 63)).tree) (PendantCases.catalog.get (52 : Fin 63)).pivot (PendantCases.catalog.get (52 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 52 r t 0 (by change 0≤_; omega)

theorem family53 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (53 : Fin 63)).tree) (PendantCases.catalog.get (53 : Fin 63)).pivot (PendantCases.catalog.get (53 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 53 r t 0 (by change 0≤_; omega)

theorem family54 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (54 : Fin 63)).tree) (PendantCases.catalog.get (54 : Fin 63)).pivot (PendantCases.catalog.get (54 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 1≤r+2*t+0
  · exact PendantCases.at_margin 54 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners54.corner54r0t0e0 R ht (by omega)

theorem family55 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (55 : Fin 63)).tree) (PendantCases.catalog.get (55 : Fin 63)).pivot (PendantCases.catalog.get (55 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 1≤r+2*t+0
  · exact PendantCases.at_margin 55 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners55.corner55r0t0e0 R ht (by omega)

theorem family56 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (56 : Fin 63)).tree) (PendantCases.catalog.get (56 : Fin 63)).pivot (PendantCases.catalog.get (56 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 56 r t 0 (by change 0≤_; omega)

theorem family57 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (57 : Fin 63)).tree) (PendantCases.catalog.get (57 : Fin 63)).pivot (PendantCases.catalog.get (57 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 57 r t 0 (by change 0≤_; omega)

theorem family58 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (58 : Fin 63)).tree) (PendantCases.catalog.get (58 : Fin 63)).pivot (PendantCases.catalog.get (58 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  exact @PendantCases.at_margin 58 r t 0 (by change 0≤_; omega)

theorem family59 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (59 : Fin 63)).tree) (PendantCases.catalog.get (59 : Fin 63)).pivot (PendantCases.catalog.get (59 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 59 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners59.corner59r0t0e0 R ht (by omega)
    · exact PendantCorners59.corner59r1t0e0 R ht (by omega)

theorem family60 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (60 : Fin 63)).tree) (PendantCases.catalog.get (60 : Fin 63)).pivot (PendantCases.catalog.get (60 : Fin 63)).outgoing r t)
      (29+2*r+2*t+1) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+1
  · exact PendantCases.at_margin 60 r t 1 enough R ht room
  · have pairs : (r=0 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩
    · exact PendantCorners60.corner60r0t0e1 R ht (by omega)

theorem family61 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (61 : Fin 63)).tree) (PendantCases.catalog.get (61 : Fin 63)).pivot (PendantCases.catalog.get (61 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 61 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners61.corner61r0t0e0 R ht (by omega)
    · exact PendantCorners61.corner61r1t0e0 R ht (by omega)

theorem family62 (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (PendantCases.catalog.get (62 : Fin 63)).tree) (PendantCases.catalog.get (62 : Fin 63)).pivot (PendantCases.catalog.get (62 : Fin 63)).outgoing r t)
      (29+2*r+2*t+0) := by
  intro V _ R ht room
  by_cases enough : 2≤r+2*t+0
  · exact PendantCases.at_margin 62 r t 0 enough R ht room
  · have pairs : (r=0 ∧ t=0) ∨ (r=1 ∧ t=0) := by omega
    rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact PendantCorners62.corner62r0t0e0 R ht (by omega)
    · exact PendantCorners62.corner62r1t0e0 R ht (by omega)

noncomputable def closed : List PendantCases.Closed := [⟨PendantCases.catalog.get (0 : Fin 63),0,fun r t => by exact @family0 r t⟩, ⟨PendantCases.catalog.get (1 : Fin 63),0,fun r t => by exact @family1 r t⟩, ⟨PendantCases.catalog.get (2 : Fin 63),0,fun r t => by exact @family2 r t⟩, ⟨PendantCases.catalog.get (3 : Fin 63),0,fun r t => by exact @family3 r t⟩, ⟨PendantCases.catalog.get (4 : Fin 63),0,fun r t => by exact @family4 r t⟩, ⟨PendantCases.catalog.get (5 : Fin 63),0,fun r t => by exact @family5 r t⟩, ⟨PendantCases.catalog.get (6 : Fin 63),0,fun r t => by exact @family6 r t⟩, ⟨PendantCases.catalog.get (7 : Fin 63),1,fun r t => by exact @family7 r t⟩, ⟨PendantCases.catalog.get (8 : Fin 63),0,fun r t => by exact @family8 r t⟩, ⟨PendantCases.catalog.get (9 : Fin 63),0,fun r t => by exact @family9 r t⟩, ⟨PendantCases.catalog.get (10 : Fin 63),0,fun r t => by exact @family10 r t⟩, ⟨PendantCases.catalog.get (11 : Fin 63),0,fun r t => by exact @family11 r t⟩, ⟨PendantCases.catalog.get (12 : Fin 63),0,fun r t => by exact @family12 r t⟩, ⟨PendantCases.catalog.get (13 : Fin 63),0,fun r t => by exact @family13 r t⟩, ⟨PendantCases.catalog.get (14 : Fin 63),0,fun r t => by exact @family14 r t⟩, ⟨PendantCases.catalog.get (15 : Fin 63),0,fun r t => by exact @family15 r t⟩, ⟨PendantCases.catalog.get (16 : Fin 63),0,fun r t => by exact @family16 r t⟩, ⟨PendantCases.catalog.get (17 : Fin 63),0,fun r t => by exact @family17 r t⟩, ⟨PendantCases.catalog.get (18 : Fin 63),0,fun r t => by exact @family18 r t⟩, ⟨PendantCases.catalog.get (19 : Fin 63),0,fun r t => by exact @family19 r t⟩, ⟨PendantCases.catalog.get (20 : Fin 63),0,fun r t => by exact @family20 r t⟩, ⟨PendantCases.catalog.get (21 : Fin 63),0,fun r t => by exact @family21 r t⟩, ⟨PendantCases.catalog.get (22 : Fin 63),0,fun r t => by exact @family22 r t⟩, ⟨PendantCases.catalog.get (23 : Fin 63),0,fun r t => by exact @family23 r t⟩, ⟨PendantCases.catalog.get (24 : Fin 63),0,fun r t => by exact @family24 r t⟩, ⟨PendantCases.catalog.get (25 : Fin 63),0,fun r t => by exact @family25 r t⟩, ⟨PendantCases.catalog.get (26 : Fin 63),0,fun r t => by exact @family26 r t⟩, ⟨PendantCases.catalog.get (27 : Fin 63),0,fun r t => by exact @family27 r t⟩, ⟨PendantCases.catalog.get (28 : Fin 63),0,fun r t => by exact @family28 r t⟩, ⟨PendantCases.catalog.get (29 : Fin 63),0,fun r t => by exact @family29 r t⟩, ⟨PendantCases.catalog.get (30 : Fin 63),0,fun r t => by exact @family30 r t⟩, ⟨PendantCases.catalog.get (31 : Fin 63),0,fun r t => by exact @family31 r t⟩, ⟨PendantCases.catalog.get (32 : Fin 63),0,fun r t => by exact @family32 r t⟩, ⟨PendantCases.catalog.get (33 : Fin 63),0,fun r t => by exact @family33 r t⟩, ⟨PendantCases.catalog.get (34 : Fin 63),0,fun r t => by exact @family34 r t⟩, ⟨PendantCases.catalog.get (35 : Fin 63),0,fun r t => by exact @family35 r t⟩, ⟨PendantCases.catalog.get (36 : Fin 63),0,fun r t => by exact @family36 r t⟩, ⟨PendantCases.catalog.get (37 : Fin 63),0,fun r t => by exact @family37 r t⟩, ⟨PendantCases.catalog.get (38 : Fin 63),0,fun r t => by exact @family38 r t⟩, ⟨PendantCases.catalog.get (39 : Fin 63),0,fun r t => by exact @family39 r t⟩, ⟨PendantCases.catalog.get (40 : Fin 63),0,fun r t => by exact @family40 r t⟩, ⟨PendantCases.catalog.get (41 : Fin 63),0,fun r t => by exact @family41 r t⟩, ⟨PendantCases.catalog.get (42 : Fin 63),0,fun r t => by exact @family42 r t⟩, ⟨PendantCases.catalog.get (43 : Fin 63),0,fun r t => by exact @family43 r t⟩, ⟨PendantCases.catalog.get (44 : Fin 63),0,fun r t => by exact @family44 r t⟩, ⟨PendantCases.catalog.get (45 : Fin 63),0,fun r t => by exact @family45 r t⟩, ⟨PendantCases.catalog.get (46 : Fin 63),0,fun r t => by exact @family46 r t⟩, ⟨PendantCases.catalog.get (47 : Fin 63),0,fun r t => by exact @family47 r t⟩, ⟨PendantCases.catalog.get (48 : Fin 63),0,fun r t => by exact @family48 r t⟩, ⟨PendantCases.catalog.get (49 : Fin 63),0,fun r t => by exact @family49 r t⟩, ⟨PendantCases.catalog.get (50 : Fin 63),0,fun r t => by exact @family50 r t⟩, ⟨PendantCases.catalog.get (51 : Fin 63),0,fun r t => by exact @family51 r t⟩, ⟨PendantCases.catalog.get (52 : Fin 63),0,fun r t => by exact @family52 r t⟩, ⟨PendantCases.catalog.get (53 : Fin 63),0,fun r t => by exact @family53 r t⟩, ⟨PendantCases.catalog.get (54 : Fin 63),0,fun r t => by exact @family54 r t⟩, ⟨PendantCases.catalog.get (55 : Fin 63),0,fun r t => by exact @family55 r t⟩, ⟨PendantCases.catalog.get (56 : Fin 63),0,fun r t => by exact @family56 r t⟩, ⟨PendantCases.catalog.get (57 : Fin 63),0,fun r t => by exact @family57 r t⟩, ⟨PendantCases.catalog.get (58 : Fin 63),0,fun r t => by exact @family58 r t⟩, ⟨PendantCases.catalog.get (59 : Fin 63),0,fun r t => by exact @family59 r t⟩, ⟨PendantCases.catalog.get (60 : Fin 63),1,fun r t => by exact @family60 r t⟩, ⟨PendantCases.catalog.get (61 : Fin 63),0,fun r t => by exact @family61 r t⟩, ⟨PendantCases.catalog.get (62 : Fin 63),0,fun r t => by exact @family62 r t⟩]

theorem same_sites : closed.map PendantCases.Closed.site=PendantCases.catalog := rfl

theorem all_counts (i : Fin 63) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get i).site.tree) (closed.get i).site.pivot
      (closed.get i).site.outgoing r t) (29+2*r+2*t+(closed.get i).extra) :=
  (closed.get i).allCounts r t

theorem strong (i : Fin 63) (h : (closed.get i).extra=0) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get i).site.tree) (closed.get i).site.pivot
      (closed.get i).site.outgoing r t) (29+2*r+2*t) := by
  intro V _ R ht size; exact all_counts i r t R ht (by rw [h]; omega)

theorem outside_uniform (i : Fin 57) (r t : ℕ) :
    Universal (PendantPivot.Growth (edge (closed.get (i.natAdd 6)).site.tree) (closed.get (i.natAdd 6)).site.pivot
      (closed.get (i.natAdd 6)).site.outgoing r t) (30+2*r+2*t) := by
  have cap : ∀ j : Fin 57, (closed.get (j.natAdd 6)).extra≤1 := by decide
  intro V _ R ht size; exact all_counts (i.natAdd 6) r t R ht (by have := cap i; omega)

theorem outside_counts :
    (Finset.univ.filter (fun i : Fin 57 => (closed.get (i.natAdd 6)).extra=0)).card=55 ∧
    (Finset.univ.filter (fun i : Fin 57 => (closed.get (i.natAdd 6)).extra≤1)).card=57 := by decide

end SumnerLocal.ThreeArmBounds.Pivot.PendantFamilies

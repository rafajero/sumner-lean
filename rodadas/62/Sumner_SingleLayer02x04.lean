import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c0997886808ad09a6 : Universal (edge c245dec2225de79ea) 13 :=
  combine_pieces c245dec2225de79ea c65e7cadb0bbe655b c2ccf8d9a4f042fd1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @c1efcd1d7c2819c67) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem c9493c3f6513c2eb0 : PortOrder.Middle (edge c5ec20cd77f955ddf) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5ec20cd77f955ddf) c6b31a1b35ea4735d 33 14 18 {8}
    [(7,8,true,0), (6,7,false,0), (10,7,false,0), (0,6,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (3,2,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (4,3,false,0), (5,3,false,0), (17,12,false,0), (9,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5ec20cd77f955ddf) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3d1cfb662f77f3d7 : Universal (edge c8de79d9e54c381ba) 19 :=
  combine_pieces c8de79d9e54c381ba c16c79a23bb67a484 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c8fd761d728921ebc) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem c84f1b17320c004e1 : Universal (edge ca1a571184679581a) 14 :=
  combine_pieces ca1a571184679581a c310b72a808fa5a12 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 6 (by exact @c80bea6bbc2f52a85) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c656046fdabe83a39 : Rule (edge c8aa7bb7a7e88e0b6) :=
  labelled_rule c8aa7bb7a7e88e0b6 c4038fb9b25c265fd c783d8d42ca6d47e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @ce37964240f60e4cc) (by decide) (by decide)

def c25764c222494607d : Rule (edge c8aa7bb7a7e88e0b6) :=
  labelled_rule c8aa7bb7a7e88e0b6 ca282e1e1c9e3dbd2 c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem cd7d3a8fbce9a8305 : PortOrder.Middle (edge c8cd944132c1627ab) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8cd944132c1627ab) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,true,0), (6,7,false,0), (10,7,false,0), (0,6,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (3,2,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (4,3,false,0), (5,3,false,0), (18,12,false,0), (9,8,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8cd944132c1627ab) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c66589bf66f2c0849 : Universal (edge c03ad17a95948fc10) 20 :=
  combine_pieces c03ad17a95948fc10 c1e9a23e9944f1979 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cc1895bc35dc55235) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem c0e6785cf748d18e9 : Universal (edge c1aa0eeaf19b4a1e3) 15 :=
  combine_pieces c1aa0eeaf19b4a1e3 c1c9b04fb126f54b5 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @cd4413e77056e9739) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def cab68e7dcd2b247a1 : Rule (edge c32d1a67cdb1dc0de) :=
  labelled_rule c32d1a67cdb1dc0de c23c160a343dda29e c783d8d42ca6d47e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @ce37964240f60e4cc) (by decide) (by decide)

theorem cd9d66f167b019017 : PortOrder.Middle (edge c8152fc31e54a6fcc) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8152fc31e54a6fcc) cdf0a28acf3bf3a76 37 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8152fc31e54a6fcc) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccf173e0f60f37eb0 : Rule (edge cfc51e6dbb96ac35c) :=
  labelled_rule cfc51e6dbb96ac35c c610b7f39ce6e06a1 c783d8d42ca6d47e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @ce37964240f60e4cc) (by decide) (by decide)

theorem c77ac37493b55e48a : PortOrder.Middle (edge c01c3a1b0a1d2bc1f) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c01c3a1b0a1d2bc1f) cc675074238b14520 39 17 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (9,8,true,0), (4,3,false,0), (5,3,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c01c3a1b0a1d2bc1f) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ced93a181d1ed3dc3 : Universal (edge c50985c34be40fda7) 12 :=
  combine_pieces c50985c34be40fda7 cd43ab3c35dd7935e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    12 1 (by exact @c3e37c52051011f38) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c8d8247e069755c46 : PortOrder.Middle (edge cad6bd82336be7b9e) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cad6bd82336be7b9e) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cad6bd82336be7b9e) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdc5739d57b532ba4 : Universal (edge ceca12a26d4aa77ea) 14 :=
  combine_pieces ceca12a26d4aa77ea c85638d6edbb9e72d ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @c1e45bf5eb5e505dd) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def cc36ed29addc4a144 : Rule (edge c8e57e401bad156fd) :=
  labelled_rule c8e57e401bad156fd c52f71ffa3a6dcd08 c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem cf875a6c0bf0bbde9 : PortOrder.Middle (edge c68c1fa8ef110527b) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c68c1fa8ef110527b) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (14,12,false,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c68c1fa8ef110527b) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2ecb2d5c599800f0 : Universal (edge cdd84dd692affdab1) 15 :=
  combine_pieces cdd84dd692affdab1 c68516c0079f9991c ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @c916d74d489969eaa) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ca9fe1c18315b6c8f : PortOrder.Middle (edge c4539a163751a2e67) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4539a163751a2e67) cdf0a28acf3bf3a76 37 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4539a163751a2e67) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c81d3a2e3841ed6be : PortOrder.Middle (edge c0562c632031a796a) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0562c632031a796a) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0562c632031a796a) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s44cap (r t : ℕ) : s44cost r t≤0 := by
  have core : s44coreCost t≤0 := by unfold s44coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s44coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s44cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem c766ae61e6a10f346 : PortOrder.Middle (edge ca49ed4195f423b48) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca49ed4195f423b48) c0b93d3bb2065d7fd 21 9 10 {0}
    [(1,0,false,0), (6,0,false,0), (11,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca49ed4195f423b48) (edge c4781a4657d72e7b6) c0b93d3bb2065d7fd {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c484b8b5a1f0eb59f : Universal (edge ca6299d68e0551478) 11 :=
  combine_pieces ca6299d68e0551478 c92db8536e87fcf72 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    10 4 (by exact @c67af0a0337f66fbc) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c0b6290c593b30f5d : Rule (edge ca49ed4195f423b48) :=
  labelled_rule ca49ed4195f423b48 cd2f8d1b79072dd7f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cd96502d4930dfc7c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1bdb745c747ad31a : Universal (edge cdabdd0480ba06589) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cdabdd0480ba06589) 24 _ R ht size
  intro U _ R ht size
  exact c2c630f56c876d35c.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c9243573465ec0024 : Universal (edge c4efb03b1b51c2bfa) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c4efb03b1b51c2bfa) 26 _ R ht size
  intro U _ R ht size
  exact c42030caf2058b6d8.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def cf43c4d6e6f974cd3 : PortOrder.Rule (edge c276f5aecc933e5b7) :=
  PortOrder.labelled c276f5aecc933e5b7 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cbae3feb513102b2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 cbae3feb513102b2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @ca0d623bc6f942077) (by exact @c7227043c9b76d235))
    c3006896dd39c50ee (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c276f5aecc933e5b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cbae3feb513102b2d c506505ea77394bb5) p)) (c3006896dd39c50ee e.1) (c3006896dd39c50ee e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c6299ebce1a1b9862 : PortOrder.Middle (edge cb37b3b37ec8271bf) 19 9 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb37b3b37ec8271bf) c27066da32f8034d3 19 9 9 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (10,7,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb37b3b37ec8271bf) (edge c4781a4657d72e7b6) c27066da32f8034d3 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce26b9500276e65c4 : Universal (edge c942f84149266465c) 10 :=
  combine_pieces c942f84149266465c c99e2fdd448761175 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @ca167a33c1f4df910) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem cd531c4c4d397f444 : Universal (edge c27f2b9c27e227d89) 10 :=
  combine_pieces c27f2b9c27e227d89 c92db8536e87fcf72 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c67af0a0337f66fbc) (by exact @c66696e2a5746efc7) (by decide) (by decide)

theorem c193888fd48474386 : PortOrder.Middle (edge c5cdc5b5443e8d474) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5cdc5b5443e8d474) c8d4aa22e0a24a807 29 13 16 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5cdc5b5443e8d474) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c763d39a3a112f91c : PortOrder.Middle (edge cf6be44fe2fad39eb) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf6be44fe2fad39eb) c867746e526138f54 31 13 17 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf6be44fe2fad39eb) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccdc01fa4854d84ba : Universal (edge c66b70e17d2f79cdf) 18 :=
  combine_pieces c66b70e17d2f79cdf c27f045482b4c24b2 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 12 (by exact @c76806c73759d4979) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem cdc4cb34cc59910ae : PortOrder.Middle (edge cf9862034749e50c5) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf9862034749e50c5) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf9862034749e50c5) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c38a2915569e1ddf9 : Universal (edge c78177deb6c7f7c53) 19 :=
  combine_pieces c78177deb6c7f7c53 c34c48e5c53b21761 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c4ce36e91b7f556f8) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem c5ccb319ab6b5ccef : PortOrder.Middle (edge c345ae72c4584c003) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c345ae72c4584c003) c6f4c42ad2995fc58 35 16 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c345ae72c4584c003) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce0c23959ec2114cb : Universal (edge cb03aa83801336a73) 20 :=
  combine_pieces cb03aa83801336a73 c96c41e37559dd2b6 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cbc9e560ed3051062) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem c03c069c628bb633d : PortOrder.Middle (edge ce7ec99ac8c66809b) 37 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce7ec99ac8c66809b) cdf0a28acf3bf3a76 37 16 18 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce7ec99ac8c66809b) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ca1109ea5d6ddbde2 : Rule (edge c5e174cefc3211edc) :=
  labelled_rule c5e174cefc3211edc c8fc51f7eb37c7936 c8e0298990ca309db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @c871379f5f095b5b6) (by decide) (by decide)

theorem c71aa50c2234d3c78 : PortOrder.Middle (edge c29edca31e17ffc2e) 31 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c29edca31e17ffc2e) c867746e526138f54 31 13 16 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c29edca31e17ffc2e) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8bb33120c5d79e30 : Universal (edge c284f9e773fc3e78e) 18 :=
  combine_pieces c284f9e773fc3e78e c65e7cadb0bbe655b ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 12 (by exact @c1efcd1d7c2819c67) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem c6ef6e9f2c94405b4 : PortOrder.Middle (edge cb0559f617144f97b) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb0559f617144f97b) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (17,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb0559f617144f97b) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca959fd6d9255e030 : Universal (edge cb601980fa515bd56) 19 :=
  combine_pieces cb601980fa515bd56 c16c79a23bb67a484 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c8fd761d728921ebc) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem c321cb3e3ad0f72aa : PortOrder.Middle (edge cddd47468db4c3b6b) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cddd47468db4c3b6b) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cddd47468db4c3b6b) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c894973ffb0d7bddb : Universal (edge cc798c3db1c05232d) 20 :=
  combine_pieces cc798c3db1c05232d c1e9a23e9944f1979 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cc1895bc35dc55235) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

theorem ca1cb0ca901243209 : PortOrder.Middle (edge ca71549c8bfb1427e) 37 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca71549c8bfb1427e) cdf0a28acf3bf3a76 37 16 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca71549c8bfb1427e) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cabc8aae16e8bb00b : Universal (edge ccd37b1464522af8c) 11 :=
  combine_pieces ccd37b1464522af8c c8e0298990ca309db c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @c871379f5f095b5b6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ccb82efb37f5a8972 : PortOrder.Middle (edge c2749f9959765d67c) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2749f9959765d67c) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2749f9959765d67c) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c45479f5725c542e0 : PortOrder.Middle (edge ca348063fec876f2f) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca348063fec876f2f) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca348063fec876f2f) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s45cap (r t : ℕ) : s45cost r t≤0 := by
  have core : s45coreCost t≤0 := by unfold s45coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s45coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s45cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem cda72f7547ce9f6e2 : Universal (edge cc40f39e42ac7af22) 12 :=
  combine_pieces cc40f39e42ac7af22 ca7041f2c8a3cbc40 c568f68d1a8440f0b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c7ef576e8d13563da) (by exact @cc0f86e6ab553ee33) (by decide) (by decide)

def c8787440767bb9ed4 : Rule (edge c7774c108142d08fe) :=
  labelled_rule c7774c108142d08fe c383e005e8275dc53 c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    4 10 (by exact @cf0dde4db00570c81) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem cd97bf691088489f3 : Universal (edge cda7f96467e305c3f) 12 :=
  combine_pieces cda7f96467e305c3f c4319013caf46d86a c311c95786471adf1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6]).get
    8 7 (by exact @cf17b60b9293016ec) (by exact @c77c5a94494286bbe) (by decide) (by decide)

theorem c23b8c1b1f88d9080 : Universal (edge cbd55ef5634f78c8d) 8 :=
  combine_pieces cbd55ef5634f78c8d c568f68d1a8440f0b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @cc0f86e6ab553ee33) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c5b392994973371dc : Rule (edge c037fbe53c22ea4e0) :=
  labelled_rule c037fbe53c22ea4e0 c383e005e8275dc53 c0f586ec1a78440ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @cf0dde4db00570c81) (by exact @c07d24bc5f9bf24bb) (by decide) (by decide)

def c2feb674fa73822df : Rule (edge c446ca70666ce9443) :=
  labelled_rule c446ca70666ce9443 c383e005e8275dc53 cdf21d382f568d3f1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @cf0dde4db00570c81) (by exact @c7122b743e5ebc906) (by decide) (by decide)

theorem c05ad0c63dfff04e5 : PortOrder.Middle (edge cce8b9326f73ebb54) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cce8b9326f73ebb54) c18ae735e395f6614 28 12 15 {0}
    [(12,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,true,0), (9,8,true,0), (11,8,true,0), (5,4,false,0), (6,4,false,0), (10,9,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cce8b9326f73ebb54) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c501a824380214b51 : Universal (edge c831777c3b08a98e4) 16 :=
  combine_pieces c831777c3b08a98e4 c4319013caf46d86a cbae3feb513102b2d ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @cf17b60b9293016ec) (by exact @ca0d623bc6f942077) (by decide) (by decide)

theorem c82c40d3e1b197335 : Universal (edge caea2234528555f82) 9 :=
  combine_pieces caea2234528555f82 c568f68d1a8440f0b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    8 2 (by exact @cc0f86e6ab553ee33) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca5ff43a2589cb74f : Rule (edge c5899820cb5795b50) :=
  labelled_rule c5899820cb5795b50 c383e005e8275dc53 cca39c7de4ad11676 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 7 (by exact @cf0dde4db00570c81) (by exact @c841a34b35e76a201) (by decide) (by decide)

theorem caff4fd9e66167c0a : Universal (edge c78388cc03dc6a7f6) 10 :=
  combine_pieces c78388cc03dc6a7f6 c568f68d1a8440f0b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @cc0f86e6ab553ee33) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce8b386fb5a78fe03 : Rule (edge c7d5e995fb98292e8) :=
  labelled_rule c7d5e995fb98292e8 c3e2c7fa60d5aaeb4 c5dd783aab561f81a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @cc98eb52b900c955f) (by decide) (by decide)

theorem cbb9acf8c099a4cf8 : Universal (edge cc2f7c8bd99c9a25c) 11 :=
  combine_pieces cc2f7c8bd99c9a25c c568f68d1a8440f0b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @cc0f86e6ab553ee33) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ca17249bcc63547dc : Rule (edge c12c3c2f80be300e2) :=
  labelled_rule c12c3c2f80be300e2 ce9a9fe1773e586bb c5dd783aab561f81a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @cc98eb52b900c955f) (by decide) (by decide)

def c57dd10f3cce674b3 : Rule (edge cafe2efcef4547cd6) :=
  labelled_rule cafe2efcef4547cd6 c383e005e8275dc53 c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cf0dde4db00570c81) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem ca9fe089b57ff5903 : PortOrder.Middle (edge cc88dac301e1f4b52) 29 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc88dac301e1f4b52) c8d4aa22e0a24a807 29 13 15 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (10,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc88dac301e1f4b52) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc06af49271e7a35c : Universal (edge c6f4075036e3ae25a) 10 :=
  combine_pieces c6f4075036e3ae25a ce626dbab01b6386f c50c47ec4eaf2916f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 3 (by exact @cfc391206943aea8b) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def cf7611cd2018b799b : Rule (edge cec7f2e58bbe3597c) :=
  labelled_rule cec7f2e58bbe3597c c383e005e8275dc53 cbcdbc32905eeba56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @cf0dde4db00570c81) (by exact @c9ead967d090b4657) (by decide) (by decide)

def c8911294b22c99604 : Rule (edge c29522abef58e09c2) :=
  labelled_rule c29522abef58e09c2 c383e005e8275dc53 ce626dbab01b6386f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @cf0dde4db00570c81) (by exact @cfc391206943aea8b) (by decide) (by decide)

def c0f7542d433800558 : Rule (edge c29522abef58e09c2) :=
  labelled_rule c29522abef58e09c2 c39922b1b82fd3bdd c9ca3f520992d01de ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c23527f3d1116a5c5) (by decide) (by decide)

def cad3461501b10718b : Rule (edge cdb6375898a05e28d) :=
  labelled_rule cdb6375898a05e28d c4038fb9b25c265fd c568f68d1a8440f0b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cc0f86e6ab553ee33) (by decide) (by decide)

theorem ccaf1a554678f42e4 : Universal (edge c3dac5a5f1977a535) 15 :=
  combine_pieces c3dac5a5f1977a535 c34c48e5c53b21761 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c4ce36e91b7f556f8) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem c8484983ebfb6ea22 : Universal (edge c60697ac9b34e62af) 16 :=
  combine_pieces c60697ac9b34e62af c96c41e37559dd2b6 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cbc9e560ed3051062) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem ccc2efcbeaed37d93 : Universal (edge ca98f18e0a2045cab) 15 :=
  combine_pieces ca98f18e0a2045cab c16c79a23bb67a484 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c8fd761d728921ebc) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem c863056399786b84b : Universal (edge c7ccfc372dfa7cd49) 16 :=
  combine_pieces c7ccfc372dfa7cd49 c1e9a23e9944f1979 c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cc1895bc35dc55235) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem s46cap (r t : ℕ) : s46cost r t≤0 := by
  have core : s46coreCost t≤0 := by unfold s46coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s46coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s46cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

noncomputable def c40832db0e7b62e99 : PortOrder.Rule (edge c8e5cb27eda418e17) :=
  PortOrder.labelled c8e5cb27eda418e17 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c6f5b1766a18fc990 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c6f5b1766a18fc990 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @cc959cc3487e55d2f) (by exact @c7227043c9b76d235))
    c3a0fa97e1afbd76a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8e5cb27eda418e17.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c6f5b1766a18fc990 c506505ea77394bb5) p)) (c3a0fa97e1afbd76a e.1) (c3a0fa97e1afbd76a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7b0ac3d73b356712 : PortOrder.Rule (edge c7c30dc279ff1c30f) :=
  PortOrder.labelled c7c30dc279ff1c30f (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c1455d859585dcebc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c1455d859585dcebc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c98fecefa9ca8977c) (by exact @c7227043c9b76d235))
    caab5e3b690674df2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7c30dc279ff1c30f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c1455d859585dcebc c506505ea77394bb5) p)) (caab5e3b690674df2 e.1) (caab5e3b690674df2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1bc33c354c9899fc : PortOrder.Rule (edge c9a3bde893cea0dcb) :=
  PortOrder.labelled c9a3bde893cea0dcb (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c7fd8e6cc023d97a4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c7fd8e6cc023d97a4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c566682f05ac16d0e) (by exact @c7227043c9b76d235))
    cfba8ad52ddb2aa79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a3bde893cea0dcb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c7fd8e6cc023d97a4 c506505ea77394bb5) p)) (cfba8ad52ddb2aa79 e.1) (cfba8ad52ddb2aa79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca9a8d0992cd63fac : PortOrder.Rule (edge c85eb8ede4142f45a) :=
  PortOrder.labelled c85eb8ede4142f45a (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c2579e5396c1563d7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c2579e5396c1563d7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c31a37cbb7ed886de) (by exact @c7227043c9b76d235))
    c3006896dd39c50ee (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c85eb8ede4142f45a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c2579e5396c1563d7 c506505ea77394bb5) p)) (c3006896dd39c50ee e.1) (c3006896dd39c50ee e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd907f8cf7348ad26 : Universal (edge c892aad55cfb8d8f5) 13 :=
  combine_pieces c892aad55cfb8d8f5 ce9a9fe1773e586bb c34528b204d6d708e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @ccd00be39ba661236) (by decide) (by decide)

theorem cfa7b51deb05d1888 : Universal (edge c01e2bb6afdafa860) 14 :=
  combine_pieces c01e2bb6afdafa860 c21d6b4b6e2e72874 c34528b204d6d708e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c96a43e456a0e89a4) (by exact @ccd00be39ba661236) (by decide) (by decide)

theorem cda260e26b445a57d : Universal (edge cca2cea911a692483) 15 :=
  combine_pieces cca2cea911a692483 c66fe8c4eedcf99b7 c34528b204d6d708e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @c05e2d8f6662d9e7a) (by exact @ccd00be39ba661236) (by decide) (by decide)

theorem c4fda4138b6609e31 : Universal (edge ca94c53015539b57a) 16 :=
  combine_pieces ca94c53015539b57a c7fad7dbefe3c57fe c34528b204d6d708e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @c4e779bf0a02d3a83) (by exact @ccd00be39ba661236) (by decide) (by decide)

theorem ce73b1d82cc4d8fb8 : Universal (edge c8c0077b631891479) 17 :=
  combine_pieces c8c0077b631891479 c2173d6f991883e70 c34528b204d6d708e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c7296313d02fa6288) (by exact @ccd00be39ba661236) (by decide) (by decide)

def c0f9e420d36363d2b : Rule (edge ce29b1ce69f361975) :=
  labelled_rule ce29b1ce69f361975 c2173d6f991883e70 cefa23799c5e63e48 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c9164976e2e0147cf : PortOrder.Middle (edge ccedb65a3466f958b) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccedb65a3466f958b) c8d4aa22e0a24a807 29 11 16 {12}
    [(11,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccedb65a3466f958b) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c1fd809797b613fc4 : Rule (edge c1db5260a2eb2f324) :=
  labelled_rule c1db5260a2eb2f324 c832253292f8d243d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c37fac7f61ad892cd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c916c7d2e5ae18028 : PortOrder.Middle (edge cb486e93e2f3f7934) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb486e93e2f3f7934) c76aa794361948092 18 8 9 {7}
    [(6,7,false,0), (8,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (5,2,true,0), (4,3,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb486e93e2f3f7934) (edge c4781a4657d72e7b6) c76aa794361948092 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c815e48245ba417eb : Universal (edge c7ffceac483649928) 10 :=
  combine_pieces c7ffceac483649928 cbcdbc32905eeba56 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @c9ead967d090b4657) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c0324a485185aa25c : PortOrder.Middle (edge c8798e2f12650ce87) 31 11 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8798e2f12650ce87) ce5e1d574d923ed61 31 11 18 {12}
    [(11,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8798e2f12650ce87) (edge c4781a4657d72e7b6) ce5e1d574d923ed61 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd0f3440488df2ae7 : Universal (edge cf26518c3639bd1ce) 14 :=
  combine_pieces cf26518c3639bd1ce cbfa326a20acdc113 c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @c880defba1914d60c) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem c99073c86a30f5a7c : Universal (edge cf16ece07f7cacdc1) 11 :=
  combine_pieces cf16ece07f7cacdc1 c9b864fd615b544d6 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @cf85807a9c359c955) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def ce851100d7b04cd91 : Rule (edge c07d00477c1a7133f) :=
  labelled_rule c07d00477c1a7133f c7f26bb9220e70106 cc9a2fe62838dd6c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @c8f988dedfd8dffda) (by decide) (by decide)

theorem c68b208bcca5037e6 : PortOrder.Middle (edge ca1e91bf9c0062650) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca1e91bf9c0062650) c4ebe8a20e51268a3 33 13 19 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca1e91bf9c0062650) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9313cff810de0bf8 : Universal (edge c07b289805597278a) 20 :=
  combine_pieces c07b289805597278a c34c48e5c53b21761 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @c4ce36e91b7f556f8) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem c4e63e7532d3a140a : Universal (edge c4ac46f07d58bc1a2) 12 :=
  combine_pieces c4ac46f07d58bc1a2 c754bb933599995cc cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @c6c42a963d26568b1) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def cc9b88136a667bd7f : Rule (edge cbc02c441613ab9bc) :=
  labelled_rule cbc02c441613ab9bc c7517c4eb6b9365ab cc9a2fe62838dd6c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @c8f988dedfd8dffda) (by decide) (by decide)

def c260a74e0303433ee : Rule (edge c5ea27d485351941d) :=
  labelled_rule c5ea27d485351941d c7517c4eb6b9365ab cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 20 (by exact @c33502228f278a7e3) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c50e6588ef7a8775e : PortOrder.Middle (edge c5d741cb0639fcb56) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5d741cb0639fcb56) c6f4c42ad2995fc58 35 15 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,7,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5d741cb0639fcb56) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca8a7d8169f793f12 : Universal (edge cd638038916337ddd) 21 :=
  combine_pieces cd638038916337ddd c96c41e37559dd2b6 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cbc9e560ed3051062) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem c568a7a5486de2f09 : Universal (edge cfa4e28513cbe4b43) 14 :=
  combine_pieces cfa4e28513cbe4b43 c31a315bceec507b8 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @cae352701552748f8) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c2b697db126b41ad9 : Rule (edge c231a4d766aae8533) :=
  labelled_rule c231a4d766aae8533 c610b7f39ce6e06a1 cd43ab3c35dd7935e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c3e37c52051011f38) (by decide) (by decide)

def c91c3d4215e499b13 : Rule (edge c4ebc20a1bb261d4b) :=
  labelled_rule c4ebc20a1bb261d4b c69d8d0d152c89ee5 cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem ca3e32d677b513aa5 : PortOrder.Middle (edge c9a351ef679640368) 37 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9a351ef679640368) cdf0a28acf3bf3a76 37 17 21 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (17,12,true,0), (10,7,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9a351ef679640368) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3d8b616264e39907 : Rule (edge c2c6b5299d62ce22e) :=
  labelled_rule c2c6b5299d62ce22e c8fc51f7eb37c7936 cd43ab3c35dd7935e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @c3e37c52051011f38) (by decide) (by decide)

def c9574036d1b8542d2 : Rule (edge c7a7fcf4b5004c588) :=
  labelled_rule c7a7fcf4b5004c588 c014a5221047c15a2 cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c3589a44521a8def6 : PortOrder.Middle (edge c268229b1102453a8) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c268229b1102453a8) cc675074238b14520 39 16 19 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (18,12,false,0), (19,12,false,0), (10,7,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c268229b1102453a8) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6ab8e7e3baf3e4bc : PortOrder.Middle (edge c5c49f1438a23a0c8) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5c49f1438a23a0c8) c867746e526138f54 31 13 18 {12}
    [(11,12,false,0), (16,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5c49f1438a23a0c8) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c147bf740c9229a4e : PortOrder.Middle (edge cb89e256dfc369fec) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb89e256dfc369fec) c43ca21eb6b2d4785 18 8 10 {7}
    [(6,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb89e256dfc369fec) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c91aedb54dfb2e700 : Universal (edge c5c213f3e7246ff68) 11 :=
  combine_pieces c5c213f3e7246ff68 c42e61edf586c36ee cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @c11ab24de65d1e436) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def ca2a75bef0ffaf7f9 : Rule (edge cabbaf58c32b4d76e) :=
  labelled_rule cabbaf58c32b4d76e cab09b8411fb99fe2 cc9a2fe62838dd6c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 10 (by exact @c30a81c0e10b8ef08) (by exact @c8f988dedfd8dffda) (by decide) (by decide)

theorem cb6e7b973e3c01b05 : Universal (edge c9da46aed31acacb5) 14 :=
  combine_pieces c9da46aed31acacb5 cbfa326a20acdc113 c65e7cadb0bbe655b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @c880defba1914d60c) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem cf58a8e58e8e5f972 : PortOrder.Middle (edge c40a1b94981414648) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c40a1b94981414648) c5fa71c215114e8e9 33 13 19 {3}
    [(2,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,false,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,true,0), (17,12,false,0), (4,3,true,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c40a1b94981414648) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ceb36ca9eff500cca : Universal (edge c7110bc4bfcdd4b92) 20 :=
  combine_pieces c7110bc4bfcdd4b92 c16c79a23bb67a484 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @c8fd761d728921ebc) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem cc45b6bfd81f4ae98 : PortOrder.Middle (edge c8ccb7f96ddbcb60a) 20 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8ccb7f96ddbcb60a) c88e487b468428362 20 8 12 {7}
    [(6,7,false,0), (11,7,false,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,2,true,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (12,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8ccb7f96ddbcb60a) (edge c4781a4657d72e7b6) c88e487b468428362 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb7fec98db3983a67 : Universal (edge c5add4d7cf61164f5) 12 :=
  combine_pieces c5add4d7cf61164f5 c310b72a808fa5a12 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @c80bea6bbc2f52a85) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c1fad710ddcbb7ebb : PortOrder.Middle (edge c8c4a288427b56956) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8c4a288427b56956) c05a36d9339086429 35 14 19 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,false,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,true,0), (17,12,false,0), (18,12,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8c4a288427b56956) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5fb1e579ac9f080c : Universal (edge cac50cf33320e3ca5) 21 :=
  combine_pieces cac50cf33320e3ca5 c1e9a23e9944f1979 c872998780397928a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cc1895bc35dc55235) (by exact @c1d56350a6516260d) (by decide) (by decide)

theorem cc877efb0291bcd18 : PortOrder.Middle (edge c8ee08b58bbcde1bc) 22 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8ee08b58bbcde1bc) c269a45ba8691d476 22 10 14 {7}
    [(6,7,false,0), (8,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (9,7,true,0), (11,7,false,0), (5,2,true,0), (10,7,true,0), (12,7,true,0), (13,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8ee08b58bbcde1bc) (edge c4781a4657d72e7b6) c269a45ba8691d476 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cac993d57d2e571a0 : Universal (edge c73a261effe60764e) 14 :=
  combine_pieces c73a261effe60764e c1c9b04fb126f54b5 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @cd4413e77056e9739) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c9354cdb0fa13f16a : Rule (edge c8c4a288427b56956) :=
  labelled_rule c8c4a288427b56956 c7ee418bb889beef0 cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @cb03968306f208b9c) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c77fc3622328a4114 : PortOrder.Middle (edge c02a91e5599c1292b) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c02a91e5599c1292b) cdf0a28acf3bf3a76 37 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (17,12,false,0), (10,7,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c02a91e5599c1292b) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc6ba1ae108ebf750 : Rule (edge c02a91e5599c1292b) :=
  labelled_rule c02a91e5599c1292b c7f27ef9b1f26ba5f cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c6c44a650f24d7f56 : PortOrder.Middle (edge c0d3ce386c53cb1bc) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0d3ce386c53cb1bc) cc675074238b14520 39 16 19 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (18,12,false,0), (19,12,false,0), (10,7,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0d3ce386c53cb1bc) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c67012c89caee4b3b : PortOrder.Middle (edge cd78b038c7d80cdc5) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd78b038c7d80cdc5) c6f4c42ad2995fc58 35 14 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (10,7,false,0), (14,12,false,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd78b038c7d80cdc5) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1753476df02bab55 : PortOrder.Middle (edge cf4461e82c1791da7) 22 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf4461e82c1791da7) c269a45ba8691d476 22 6 11 {7}
    [(6,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (11,7,true,0), (12,7,true,0), (8,7,false,0), (5,2,false,0), (9,7,false,0), (10,7,false,0), (13,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf4461e82c1791da7) (edge c4781a4657d72e7b6) c269a45ba8691d476 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf9d4c8939fa743cd : Universal (edge cb6bffbdd9d18e521) 15 :=
  combine_pieces cb6bffbdd9d18e521 c68516c0079f9991c cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @c916d74d489969eaa) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c6dc29d6fe8398ab2 : Universal (edge cbfdfe6567bcc7318) 12 :=
  combine_pieces cbfdfe6567bcc7318 cd43ab3c35dd7935e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @c3e37c52051011f38) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd7f1865c6f74a871 : Rule (edge cd78b038c7d80cdc5) :=
  labelled_rule cd78b038c7d80cdc5 c2be4a491bcf37cda cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c0d4df28b8d4e045e : PortOrder.Middle (edge c1e711aa4f8632698) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1e711aa4f8632698) cdf0a28acf3bf3a76 37 15 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (15,12,false,0), (10,7,false,0), (18,12,false,0), (19,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1e711aa4f8632698) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfd9864ee1d9e96f1 : PortOrder.Middle (edge c3f0ef14818b3e1b9) 23 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3f0ef14818b3e1b9) c5415570151a43638 23 6 11 {7}
    [(6,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (11,7,true,0), (12,7,true,0), (8,7,false,0), (9,7,false,0), (5,2,false,0), (10,7,false,0), (13,7,false,0), (14,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3f0ef14818b3e1b9) (edge c4781a4657d72e7b6) c5415570151a43638 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c66bb09cdfcc43dc9 : Rule (edge c1e711aa4f8632698) :=
  labelled_rule c1e711aa4f8632698 c0b149af1820c471a cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem c71ce7391a8421b00 : PortOrder.Middle (edge c8607c72861179502) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8607c72861179502) c6f4c42ad2995fc58 35 14 19 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8607c72861179502) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c357c6819ea570093 : PortOrder.Middle (edge ceca171e62d288079) 22 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ceca171e62d288079) c269a45ba8691d476 22 6 11 {7}
    [(6,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (11,7,true,0), (12,7,true,0), (13,7,true,0), (5,2,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ceca171e62d288079) (edge c4781a4657d72e7b6) c269a45ba8691d476 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd9fa4fb5ab64a335 : Universal (edge c99997938bcb6729c) 12 :=
  combine_pieces c99997938bcb6729c cd43ab3c35dd7935e c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @c3e37c52051011f38) (by exact @c23283b870e88006f) (by decide) (by decide)

def cd0ff5a8e7557e551 : Rule (edge c8607c72861179502) :=
  labelled_rule c8607c72861179502 cdc02e8a138f99634 cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @c0c476df98893d82f) (by decide) (by decide)

theorem s47cap (r t : ℕ) : s47cost r t≤1 := by
  have core : s47coreCost t≤0 := by unfold s47coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s47coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s47cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

noncomputable def c6dfc63127f0784c3 : PortOrder.Rule (edge cc4ad592b83dc5504) :=
  PortOrder.labelled cc4ad592b83dc5504 (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c6f5b1766a18fc990 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c6f5b1766a18fc990 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @cc959cc3487e55d2f) (by exact @c7227043c9b76d235))
    c3a0fa97e1afbd76a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc4ad592b83dc5504.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c6f5b1766a18fc990 c506505ea77394bb5) p)) (c3a0fa97e1afbd76a e.1) (c3a0fa97e1afbd76a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca379b356089d22b4 : PortOrder.Rule (edge c126a45bb7f14bc6e) :=
  PortOrder.labelled c126a45bb7f14bc6e (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c7fd8e6cc023d97a4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c7fd8e6cc023d97a4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @c566682f05ac16d0e) (by exact @c7227043c9b76d235))
    cfba8ad52ddb2aa79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c126a45bb7f14bc6e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c7fd8e6cc023d97a4 c506505ea77394bb5) p)) (cfba8ad52ddb2aa79 e.1) (cfba8ad52ddb2aa79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf0f69798e30a483a : PortOrder.Rule (edge c0d75d358b4f40f14) :=
  PortOrder.labelled c0d75d358b4f40f14 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c2579e5396c1563d7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c2579e5396c1563d7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @c31a37cbb7ed886de) (by exact @c7227043c9b76d235))
    c3006896dd39c50ee (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0d75d358b4f40f14.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c2579e5396c1563d7 c506505ea77394bb5) p)) (c3006896dd39c50ee e.1) (c3006896dd39c50ee e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ce0225049be2d7e4d : PortOrder.Middle (edge c7e393f31fca1f38e) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7e393f31fca1f38e) c27066da32f8034d3 19 8 9 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (10,7,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7e393f31fca1f38e) (edge c4781a4657d72e7b6) c27066da32f8034d3 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfd814451cbd35884 : Universal (edge c4097e6f113926cbb) 10 :=
  combine_pieces c4097e6f113926cbb cd350978868b6fc07 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @cd3753819a5643d71) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c9fba0585673821ac : Universal (edge c57cc2276582ae1d4) 11 :=
  combine_pieces c57cc2276582ae1d4 c40028f68132777da c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @c346a117fa12b4295) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c8f71a34f41dc0154 : PortOrder.Middle (edge cd406d727ff82d461) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd406d727ff82d461) c8d4aa22e0a24a807 29 12 16 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd406d727ff82d461) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc5eac36468174fe4 : Universal (edge c0ad30391f10776ba) 10 :=
  combine_pieces c0ad30391f10776ba cbcdbc32905eeba56 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 4 (by exact @c9ead967d090b4657) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c980d595c73511161 : Rule (edge c552f12ec5fb9408e) :=
  labelled_rule c552f12ec5fb9408e c39922b1b82fd3bdd c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @caf6e06d667b5797b) (by decide) (by decide)

theorem c270f27a34a55e925 : PortOrder.Middle (edge ce82958ea3625a8a1) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce82958ea3625a8a1) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce82958ea3625a8a1) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf944f177c62b30ba : Universal (edge c12f019cdbf4c14e2) 11 :=
  combine_pieces c12f019cdbf4c14e2 c9b864fd615b544d6 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @cf85807a9c359c955) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c395810d55945eb72 : Rule (edge c3e8bdbe7bf240bbe) :=
  labelled_rule c3e8bdbe7bf240bbe c7f26bb9220e70106 c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @caf6e06d667b5797b) (by decide) (by decide)

theorem cc5d3627f2d3801a9 : PortOrder.Middle (edge c81ef3b5b5cf24d32) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c81ef3b5b5cf24d32) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (10,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c81ef3b5b5cf24d32) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c26d373fd37d1ff4c : Universal (edge cf68f7a128d28a37a) 19 :=
  combine_pieces cf68f7a128d28a37a c34c48e5c53b21761 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c4ce36e91b7f556f8) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

theorem c6f2bcc9fa0fc9383 : Universal (edge c18cd7645a3bc0f8b) 12 :=
  combine_pieces c18cd7645a3bc0f8b c754bb933599995cc c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @c6c42a963d26568b1) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def cdca0763fdda3390c : Rule (edge c6beceded906bf7e8) :=
  labelled_rule c6beceded906bf7e8 c7517c4eb6b9365ab c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @caf6e06d667b5797b) (by decide) (by decide)

def cca1dc65d31eb5304 : Rule (edge c6beceded906bf7e8) :=
  labelled_rule c6beceded906bf7e8 c23c160a343dda29e c8e0298990ca309db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c871379f5f095b5b6) (by decide) (by decide)

theorem c8e01e27278f38873 : PortOrder.Middle (edge cd37e5af9e18107e7) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd37e5af9e18107e7) c6f4c42ad2995fc58 35 16 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (10,7,true,0), (9,8,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd37e5af9e18107e7) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce1b74a97c3b5b5e6 : Universal (edge c8fae26dcea24dc39) 20 :=
  combine_pieces c8fae26dcea24dc39 c96c41e37559dd2b6 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cbc9e560ed3051062) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

theorem c5bd99587f3e7f198 : Universal (edge c5146a072ff53bfcc) 14 :=
  combine_pieces c5146a072ff53bfcc c31a315bceec507b8 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @cae352701552748f8) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c30d9d2e0b1572641 : Rule (edge c0c8e3f34e95c0edc) :=
  labelled_rule c0c8e3f34e95c0edc c610b7f39ce6e06a1 c8e0298990ca309db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @c871379f5f095b5b6) (by decide) (by decide)

theorem c6ba72d659c3c389d : PortOrder.Middle (edge c1f572f441ebd59fa) 37 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1f572f441ebd59fa) cdf0a28acf3bf3a76 37 16 18 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (8,7,false,0), (10,7,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1f572f441ebd59fa) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca2546658c348dac7 : PortOrder.Middle (edge c1914b8d39b66de7f) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1914b8d39b66de7f) cdbccbc9a29336aa9 31 13 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,false,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1914b8d39b66de7f) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf1a998cb83764d7f : Universal (edge cbabb26eb14f8600c) 11 :=
  combine_pieces cbabb26eb14f8600c c42e61edf586c36ee c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 4 (by exact @c11ab24de65d1e436) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c30cc7cdb28f422c9 : Rule (edge c53b4300778f31b6a) :=
  labelled_rule c53b4300778f31b6a cab09b8411fb99fe2 c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @caf6e06d667b5797b) (by decide) (by decide)

theorem cbde26e502c29a9c0 : PortOrder.Middle (edge cff1bf9da3d511108) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff1bf9da3d511108) c5fa71c215114e8e9 33 14 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,false,0), (8,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (9,8,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff1bf9da3d511108) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1ac84a7b1c7eb348 : Universal (edge cd704c9696bcf6e17) 19 :=
  combine_pieces cd704c9696bcf6e17 c16c79a23bb67a484 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c8fd761d728921ebc) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

theorem c2d99a15e25093372 : Universal (edge ca15bb3705052a85a) 12 :=
  combine_pieces ca15bb3705052a85a c310b72a808fa5a12 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @c80bea6bbc2f52a85) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c001acccb79a7759e : Rule (edge c1c8bbaa1fe7b7347) :=
  labelled_rule c1c8bbaa1fe7b7347 ca282e1e1c9e3dbd2 c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @caf6e06d667b5797b) (by decide) (by decide)

theorem ce330cdd5d382e3a6 : PortOrder.Middle (edge cd40e23f9516ffa10) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd40e23f9516ffa10) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (10,7,false,0), (9,8,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd40e23f9516ffa10) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6abc04017bf5948b : Universal (edge c2ee9d6fa288facb0) 20 :=
  combine_pieces c2ee9d6fa288facb0 c1e9a23e9944f1979 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cc1895bc35dc55235) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

theorem cef1d86588631cc59 : Universal (edge c74cece436e8ac6ef) 14 :=
  combine_pieces c74cece436e8ac6ef c1c9b04fb126f54b5 c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @cd4413e77056e9739) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem cf0a6ff45ab4b9bfe : PortOrder.Middle (edge cbcba2a233b10ec71) 37 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbcba2a233b10ec71) cdf0a28acf3bf3a76 37 16 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (8,7,false,0), (10,7,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbcba2a233b10ec71) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c02afc26db23a6aec : PortOrder.Middle (edge c7b55bc0fca1fa00e) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7b55bc0fca1fa00e) c4ebe8a20e51268a3 33 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (10,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7b55bc0fca1fa00e) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c723636677604c06d : Universal (edge ca3b71a8bdad39a2b) 12 :=
  combine_pieces ca3b71a8bdad39a2b c85638d6edbb9e72d c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @c1e45bf5eb5e505dd) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c914c9b1e526500b8 : Rule (edge c5deec50cfd77b389) :=
  labelled_rule c5deec50cfd77b389 c52f71ffa3a6dcd08 c933ed1aab9ab1dce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @caf6e06d667b5797b) (by decide) (by decide)

theorem c62bca43aaaa72bc1 : Universal (edge c1cce1003aad0d521) 11 :=
  combine_pieces c1cce1003aad0d521 c8e0298990ca309db c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @c871379f5f095b5b6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c97fe6fed25de450a : PortOrder.Middle (edge c8d5c7f6f49797f90) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8d5c7f6f49797f90) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (10,7,false,0), (9,8,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8d5c7f6f49797f90) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9104e3070ba35360 : PortOrder.Middle (edge c6a92c7c1f4829b7d) 21 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6a92c7c1f4829b7d) c64d7409049384c3a 21 6 10 {7}
    [(6,7,true,0), (11,7,true,0), (12,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (8,7,false,0), (9,7,false,0), (3,2,false,0), (5,2,false,0), (4,3,false,0), (10,7,false,0), (13,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6a92c7c1f4829b7d) (edge c4781a4657d72e7b6) c64d7409049384c3a {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd5d0cbd61b747268 : Universal (edge c41c40f79e1069429) 15 :=
  combine_pieces c41c40f79e1069429 c68516c0079f9991c c147beb9bb9d8fad7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 4 (by exact @c916d74d489969eaa) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c8adb776cc1c6ddd1 : PortOrder.Middle (edge cbc4ecf2b150b1c1a) 37 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbc4ecf2b150b1c1a) cdf0a28acf3bf3a76 37 16 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (8,7,false,0), (10,7,false,0), (9,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbc4ecf2b150b1c1a) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc247a09b5e707425 : PortOrder.Middle (edge c3254c01fea9b134a) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3254c01fea9b134a) c6f4c42ad2995fc58 35 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (10,7,false,0), (9,8,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3254c01fea9b134a) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdcda70eef9098637 : PortOrder.Middle (edge cf13aedc6a4379da7) 20 5 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf13aedc6a4379da7) c64d7409049384c3a 20 5 10 {7}
    [(6,7,true,0), (11,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (12,7,true,0), (13,7,true,0), (3,2,false,0), (5,2,false,0), (4,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf13aedc6a4379da7) (edge c4781a4657d72e7b6) c64d7409049384c3a {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5ef8e51e1b55b803 : Universal (edge c5803ce7e2d13e4f1) 11 :=
  combine_pieces c5803ce7e2d13e4f1 c8e0298990ca309db c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @c871379f5f095b5b6) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s48cap (r t : ℕ) : s48cost r t≤0 := by
  have core : s48coreCost t≤0 := by unfold s48coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s48coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s48cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem cc755469994a8da9b : Universal (edge cbeb784bbf143d076) 12 :=
  combine_pieces cbeb784bbf143d076 caa9b670edd814cb1 c568f68d1a8440f0b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c834a1ebfbea65086) (by exact @cc0f86e6ab553ee33) (by decide) (by decide)

noncomputable def c44b12da11634f46f : PortOrder.Rule (edge c69b5e50dc3b6ff13) :=
  PortOrder.labelled c69b5e50dc3b6ff13 (PortOrder.four 4 0 6 0) (PortOrder.four 4 0 8 0) (PortOrder.four 10 0 8 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @cc959cc3487e55d2f) (by exact @c7227043c9b76d235))
    ced0d2709054cc381 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c69b5e50dc3b6ff13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c6f5b1766a18fc990 c506505ea77394bb5) p)) (ced0d2709054cc381 e.1) (ced0d2709054cc381 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def ca55f25ab66d968e0 : Rule (edge c0263fe2e556288ab) :=
  labelled_rule c0263fe2e556288ab c383e005e8275dc53 cd90f9223d430b4a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4)]).get
    4 5 (by exact @cf0dde4db00570c81) (by exact @c6084190c8e7e70e9) (by decide) (by decide)

theorem c080941558458966f : Universal (edge c0859d8bb90f8dd85) 9 :=
  combine_pieces c0859d8bb90f8dd85 c36c05ec2d06bec65 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inl 5]).get
    8 3 (by exact @c93ed568142a2caad) (by exact @c66696e2a5746efc7) (by decide) (by decide)

noncomputable def c691fc2e451dc2a8d : PortOrder.Rule (edge cccd184d235d4079b) :=
  PortOrder.labelled cccd184d235d4079b (PortOrder.four 4 0 7 0) (PortOrder.four 4 0 8 0) (PortOrder.four 11 0 8 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @c98fecefa9ca8977c) (by exact @c7227043c9b76d235))
    c55e781bec89bfdc1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cccd184d235d4079b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c1455d859585dcebc c506505ea77394bb5) p)) (c55e781bec89bfdc1 e.1) (c55e781bec89bfdc1 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c8c9a3770e6113482 : Rule (edge c17f902d249816877) :=
  labelled_rule c17f902d249816877 c383e005e8275dc53 c61c0e340bc2fa168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cf0dde4db00570c81) (by exact @c702a2437bd6fe094) (by decide) (by decide)

theorem c109dd40f9fd4dde2 : Universal (edge c49eef9924f4f152b) 9 :=
  combine_pieces c49eef9924f4f152b cf1cf68317e7be913 c50c47ec4eaf2916f ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5]).get
    8 3 (by exact @c125e1fe7632b9bdf) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def ca4ebeffda0264515 : Rule (edge c17f902d249816877) :=
  labelled_rule c17f902d249816877 c1fbf6d32ad0cb882 c9ca3f520992d01de ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 1]).get
    2 8 (by exact @cb9ea8b28f7e03af2) (by exact @c23527f3d1116a5c5) (by decide) (by decide)

theorem c15a75a65ccbfa95e : PortOrder.Middle (edge c9b68136547c7ff2f) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9b68136547c7ff2f) c18ae735e395f6614 28 12 15 {0}
    [(12,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,true,0), (11,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9b68136547c7ff2f) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1867959f3cb216d8 : Universal (edge c7405977c667aa96e) 16 :=
  combine_pieces c7405977c667aa96e c34528b204d6d708e cf03ed0f1b816dcff ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 11 (by exact @ccd00be39ba661236) (by exact @c13356b211ba102cf) (by decide) (by decide)

theorem ca671735f1088d2c6 : PortOrder.Middle (edge cea65d2558dcf7ba4) 30 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cea65d2558dcf7ba4) c28ee27672f087794 30 13 16 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,true,0), (11,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cea65d2558dcf7ba4) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cbb249d7b1a2c37e8 : Rule (edge c966bfe0e499b883b) :=
  labelled_rule c966bfe0e499b883b c506505ea77394bb5 cf4983c7147e97df8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @cbeff349859b44c79) (by decide) (by decide)

def c8bea219a65dd8c0a : Rule (edge c966bfe0e499b883b) :=
  labelled_rule c966bfe0e499b883b c383e005e8275dc53 ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2)]).get
    4 4 (by exact @cf0dde4db00570c81) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c9bce89ce5722ffe9 : Rule (edge c18480907fdbc23d3) :=
  labelled_rule c18480907fdbc23d3 c3e2c7fa60d5aaeb4 c9ca3f520992d01de ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c23527f3d1116a5c5) (by decide) (by decide)

theorem c1b8bdc504dfac644 : PortOrder.Middle (edge c5053912c1bbf2348) 32 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5053912c1bbf2348) c35af190439e57325 32 13 18 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,true,0), (11,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (14,0,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5053912c1bbf2348) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca488686db17afabb : Universal (edge ce3deb0aaa3c32047) 19 :=
  combine_pieces ce3deb0aaa3c32047 c21d6b4b6e2e72874 c72a95c2759a3df72 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @cb66b0028285dbbec) (by decide) (by decide)

theorem ca1051259656532a4 : PortOrder.Middle (edge c9f8bb8a6ad7e0255) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9f8bb8a6ad7e0255) c2ac5dcf935317cd9 34 14 18 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,true,0), (11,8,true,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (16,0,true,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9f8bb8a6ad7e0255) (edge c4781a4657d72e7b6) c2ac5dcf935317cd9 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce737eb393aa11a13 : Universal (edge c287763cc3163a99a) 20 :=
  combine_pieces c287763cc3163a99a c66fe8c4eedcf99b7 c72a95c2759a3df72 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def c17a1888800bdfb98 : Rule (edge c9f8bb8a6ad7e0255) :=
  labelled_rule c9f8bb8a6ad7e0255 c21d6b4b6e2e72874 c208d5988094fd77a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 19 (by exact @c96a43e456a0e89a4) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem c717ee340ee776144 : Universal (edge c1f096aee7bec88c4) 21 :=
  combine_pieces c1f096aee7bec88c4 c7fad7dbefe3c57fe c72a95c2759a3df72 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def c49de8192596ce994 : Rule (edge cac45880fc3c23984) :=
  labelled_rule cac45880fc3c23984 c66fe8c4eedcf99b7 c208d5988094fd77a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @c05e2d8f6662d9e7a) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def c191366288c3d19d9 : Rule (edge c2a9adb746aed30a8) :=
  labelled_rule c2a9adb746aed30a8 c7fad7dbefe3c57fe c208d5988094fd77a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @c4e779bf0a02d3a83) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def cba1ccc60ee7a89a3 : Rule (edge cbee1a405e117582f) :=
  labelled_rule cbee1a405e117582f c2173d6f991883e70 c208d5988094fd77a ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c7296313d02fa6288) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem c5792096efbc76a0f : PortOrder.Middle (edge c888dace98e5b32ab) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c888dace98e5b32ab) c8d4aa22e0a24a807 29 12 15 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c888dace98e5b32ab) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7e1ebeaf06c07d6c : PortOrder.Middle (edge c7c3f8823b5a4dcd3) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7c3f8823b5a4dcd3) c867746e526138f54 31 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7c3f8823b5a4dcd3) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4cd39b3f7a6e9647 : Universal (edge caeb68b79109ec37f) 14 :=
  combine_pieces caeb68b79109ec37f c4319013caf46d86a c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @cf17b60b9293016ec) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem cafe944af5d30d55a : PortOrder.Middle (edge ce8bb0c5fb8215bc7) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce8bb0c5fb8215bc7) c4ebe8a20e51268a3 33 14 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce8bb0c5fb8215bc7) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c615c3c2af3351b93 : Rule (edge c1dc981a3aee95fff) :=
  labelled_rule c1dc981a3aee95fff c23c160a343dda29e c568f68d1a8440f0b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @cc0f86e6ab553ee33) (by decide) (by decide)

def c91a835f0916137d5 : Rule (edge c1dc981a3aee95fff) :=
  labelled_rule c1dc981a3aee95fff c383e005e8275dc53 c754bb933599995cc ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 12 (by exact @cf0dde4db00570c81) (by exact @c6c42a963d26568b1) (by decide) (by decide)

theorem cc65646022cc90ae5 : Universal (edge c3b6e140063d89637) 20 :=
  combine_pieces c3b6e140063d89637 c34c48e5c53b21761 c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @c4ce36e91b7f556f8) (by exact @cb66b0028285dbbec) (by decide) (by decide)

theorem cf156c4822330f8c6 : PortOrder.Middle (edge c215debdea611b5de) 35 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c215debdea611b5de) c6f4c42ad2995fc58 35 16 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (16,12,true,0), (9,8,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c215debdea611b5de) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cde8e3eecb12f8a74 : Rule (edge c62044e340c244226) :=
  labelled_rule c62044e340c244226 c610b7f39ce6e06a1 c568f68d1a8440f0b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @cc0f86e6ab553ee33) (by decide) (by decide)

def cc2a63c26dd36cf57 : Rule (edge c62044e340c244226) :=
  labelled_rule c62044e340c244226 c383e005e8275dc53 c31a315bceec507b8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cf0dde4db00570c81) (by exact @cae352701552748f8) (by decide) (by decide)

theorem cd1a889737e38d8a5 : Universal (edge cd69d350a9a0d214a) 21 :=
  combine_pieces cd69d350a9a0d214a c96c41e37559dd2b6 c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cbc9e560ed3051062) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def cd1df634215d6efc1 : Rule (edge ce89d9ed73d7d5a44) :=
  labelled_rule ce89d9ed73d7d5a44 c69d8d0d152c89ee5 c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @cc9f72d394a53c4be) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def c1d61eebe3716fe0a : Rule (edge cdbe89750401a784c) :=
  labelled_rule cdbe89750401a784c c014a5221047c15a2 c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @cc8b27ec988f3f5f0) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem ccd617f2b783ae3d8 : PortOrder.Middle (edge cda4a1a7fb772b377) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cda4a1a7fb772b377) c867746e526138f54 31 13 18 {12}
    [(11,12,false,0), (16,12,false,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cda4a1a7fb772b377) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf8e56d1abc4f71f2 : Universal (edge c2e24559afd291933) 14 :=
  combine_pieces c2e24559afd291933 c4319013caf46d86a c65e7cadb0bbe655b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 9 (by exact @cf17b60b9293016ec) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c7375d93a56607d64 : PortOrder.Middle (edge ccaa936130dfa6e9b) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccaa936130dfa6e9b) c5fa71c215114e8e9 33 13 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (10,7,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,false,0), (17,12,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccaa936130dfa6e9b) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c83180da294e92bd1 : Universal (edge c3616f6e4ac554b05) 20 :=
  combine_pieces c3616f6e4ac554b05 c16c79a23bb67a484 c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @c8fd761d728921ebc) (by exact @cb66b0028285dbbec) (by decide) (by decide)

theorem c6b58303018504782 : PortOrder.Middle (edge c27e9ffcee3ec83e5) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c27e9ffcee3ec83e5) c6f4c42ad2995fc58 35 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (15,12,false,0), (9,8,false,0), (17,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c27e9ffcee3ec83e5) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c90ba040ac1522cd1 : Rule (edge c4a4069dd9142a24c) :=
  labelled_rule c4a4069dd9142a24c c383e005e8275dc53 c1c9b04fb126f54b5 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cf0dde4db00570c81) (by exact @cd4413e77056e9739) (by decide) (by decide)

theorem cd6cc7d180710738a : Universal (edge c86df479e7742e0d8) 21 :=
  combine_pieces c86df479e7742e0d8 c1e9a23e9944f1979 c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cc1895bc35dc55235) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def c4e075bdc447c2686 : Rule (edge c27e9ffcee3ec83e5) :=
  labelled_rule c27e9ffcee3ec83e5 c7ee418bb889beef0 c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @cb03968306f208b9c) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def c6ee6077b9f50288a : Rule (edge ca9849b6c675df3e1) :=
  labelled_rule ca9849b6c675df3e1 c7f27ef9b1f26ba5f c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @c5386fa7250073d7f) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem c1c64c0437fe0f5c7 : PortOrder.Middle (edge cff68caf4e578af57) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff68caf4e578af57) c4ebe8a20e51268a3 33 13 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff68caf4e578af57) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccc54d199c97361d8 : PortOrder.Middle (edge cf8485021d3b5a168) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8485021d3b5a168) c6f4c42ad2995fc58 35 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (14,12,false,0), (9,8,false,0), (15,12,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8485021d3b5a168) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c22f5a734915c3451 : Rule (edge cf8485021d3b5a168) :=
  labelled_rule cf8485021d3b5a168 c2be4a491bcf37cda c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @c3c9adf61a4170915) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

def c299de8de1bba6a9b : Rule (edge c5448a728d3906c38) :=
  labelled_rule c5448a728d3906c38 c0b149af1820c471a c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @cf7b5129eaf284fbc) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem cffcd4787a6f46503 : PortOrder.Middle (edge c4b2aded8ef9f8902) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4b2aded8ef9f8902) c6f4c42ad2995fc58 35 14 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (13,12,false,0), (9,8,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4b2aded8ef9f8902) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb35a43b76d4fe057 : Rule (edge c4b2aded8ef9f8902) :=
  labelled_rule c4b2aded8ef9f8902 cdc02e8a138f99634 c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @ca56b91a581e8b1a1) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem s49cap (r t : ℕ) : s49cost r t≤0 := by
  have core : s49coreCost t≤0 := by unfold s49coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s49coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s49cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> decide

def cf9348543b5f16353 : Rule (edge c0b117ba11e5a5df7) :=
  labelled_rule c0b117ba11e5a5df7 c23c160a343dda29e cf3bd109aaa10e85b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @cb144d1a25d22b7bf) (by decide) (by decide)

def c6338fd1b19a0da7d : Rule (edge c0b117ba11e5a5df7) :=
  labelled_rule c0b117ba11e5a5df7 c506505ea77394bb5 cca1f74b96e0edf07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cba4a17370979d23b) (by decide) (by decide)

theorem cb1afc935fbcf5c70 : Universal (edge cdedd416d164ddea4) 13 :=
  LeafCertificates.relabel cdedd416d164ddea4 c0b149af1820c471a ([4, 0, 5, 1, 2, 3, 6, 7]).get false (by decide) (by decide) (by exact @cf7b5129eaf284fbc) (by decide)

def cae5f16a70ea315e2 : Rule (edge cdbad7964d0951daf) :=
  labelled_rule cdbad7964d0951daf c23c160a343dda29e c8acd22520f9aa23f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @ceba11da9a65d539d) (by decide) (by decide)

theorem c54477adfe165d111 : Universal (edge cc29bd1f2ddfd42d2) 9 :=
  combine_pieces cc29bd1f2ddfd42d2 cb3b354b04579d42e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @c99dc381d249891b3) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c05d900b71ee974e3 : Rule (edge c7e84a360dba44b74) :=
  labelled_rule c7e84a360dba44b74 c506505ea77394bb5 c06182d31e4a7708e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @caff977fb18a39ff8) (by decide) (by decide)

def cbad1907718cc8a52 : Rule (edge c7e84a360dba44b74) :=
  labelled_rule c7e84a360dba44b74 c6908af8c87dfe9b6 c172e4b305cc7c09e ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 1, .inl 2]).get
    4 4 (by exact @cad6b16d14ebaaee9) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

def caaa6e8a1336e3da4 : Rule (edge cdeee31a2fc84d9d5) :=
  labelled_rule cdeee31a2fc84d9d5 c39922b1b82fd3bdd c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3)]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

def cef062710447bfc85 : Rule (edge cdeee31a2fc84d9d5) :=
  labelled_rule cdeee31a2fc84d9d5 c333a878e83ea8d96 cb0d132f76ada3f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @cdcc3b1dbe086faa5) (by decide) (by decide)

def c9bcde562d80f87cf : Rule (edge c862a82ef2a048983) :=
  labelled_rule c862a82ef2a048983 ca62d18ca48b3dfa8 c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    4 4 (by exact @c0438b30a0b68fe7b) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

def c74aea2a9efb6162b : Rule (edge c862a82ef2a048983) :=
  labelled_rule c862a82ef2a048983 c318e866e782d32cc cb0d132f76ada3f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @cdcc3b1dbe086faa5) (by decide) (by decide)

theorem c71f8ee6e417ae2da : Universal (edge c718cde28ceb85db4) 9 :=
  combine_pieces c718cde28ceb85db4 ccd89de65e24d098e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 1 (by exact @c4979563de18cf30e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cdd1549432abe7153 : Rule (edge c7fb37e8086f254e6) :=
  labelled_rule c7fb37e8086f254e6 cf6e31052a120d75e cca1f74b96e0edf07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10)]).get
    2 14 (by exact @c7a9b827b73cf5980) (by exact @cba4a17370979d23b) (by decide) (by decide)

def cfa08d25f25ea1857 : Rule (edge cdae562db2e485a76) :=
  labelled_rule cdae562db2e485a76 cf6e31052a120d75e cd7ed48f4e3a3c5e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 8), .inr (.inl 9)]).get
    2 12 (by exact @c7a9b827b73cf5980) (by exact @c271d0f535e275189) (by decide) (by decide)

def ce1943e44d1c63b35 : Rule (edge c8e8ff38463e16155) :=
  labelled_rule c8e8ff38463e16155 c4038fb9b25c265fd cf3bd109aaa10e85b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @cb144d1a25d22b7bf) (by decide) (by decide)

def c6984d60468b6e66c : Rule (edge c8e8ff38463e16155) :=
  labelled_rule c8e8ff38463e16155 c506505ea77394bb5 cd7ed48f4e3a3c5e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c271d0f535e275189) (by decide) (by decide)

def c891a1e92bc71c83a : Rule (edge cc7ac7804b3d6750c) :=
  labelled_rule cc7ac7804b3d6750c c4038fb9b25c265fd c72ab5b6b88a98a53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cb2ff6eb1c45fce0f) (by decide) (by decide)

def c136a012994b1e61e : Rule (edge cc7ac7804b3d6750c) :=
  labelled_rule cc7ac7804b3d6750c c4781a4657d72e7b6 cd7ed48f4e3a3c5e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @c271d0f535e275189) (by decide) (by decide)

def cd1d2763e27db1777 : Rule (edge c8bcea64d9e92a8eb) :=
  labelled_rule c8bcea64d9e92a8eb ca62d18ca48b3dfa8 cca1f74b96e0edf07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @c0438b30a0b68fe7b) (by exact @cba4a17370979d23b) (by decide) (by decide)

def cf8685f2efa9578ed : Rule (edge c34ae64f0e0c4b4e4) :=
  labelled_rule c34ae64f0e0c4b4e4 c4038fb9b25c265fd cb0d132f76ada3f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @cdcc3b1dbe086faa5) (by decide) (by decide)

def cb1ce902393d4b7fb : Rule (edge c34ae64f0e0c4b4e4) :=
  labelled_rule c34ae64f0e0c4b4e4 c7f26bb9220e70106 c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inl 4]).get
    8 4 (by exact @ccc703347109a2ab0) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

def cd581c8c16815d873 : Rule (edge c484ab698c40d02d3) :=
  labelled_rule c484ab698c40d02d3 c23c160a343dda29e cb0d132f76ada3f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @cdcc3b1dbe086faa5) (by decide) (by decide)

def c88b71e63a1de77ee : Rule (edge c484ab698c40d02d3) :=
  labelled_rule c484ab698c40d02d3 c7517c4eb6b9365ab c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inl 4, .inl 5]).get
    10 4 (by exact @c33502228f278a7e3) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

def c64869bca95023393 : Rule (edge c7f48d7b81c67ea34) :=
  labelled_rule c7f48d7b81c67ea34 c7517c4eb6b9365ab cd7ed48f4e3a3c5e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inl 4, .inl 5]).get
    10 12 (by exact @c33502228f278a7e3) (by exact @c271d0f535e275189) (by decide) (by decide)

def c9e03781cc6ba7f08 : Rule (edge cf0cc0ed78b44d55a) :=
  labelled_rule cf0cc0ed78b44d55a c333a878e83ea8d96 cf3bd109aaa10e85b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @cb144d1a25d22b7bf) (by decide) (by decide)

def c9903f9d3317e8e30 : Rule (edge cf0cc0ed78b44d55a) :=
  labelled_rule cf0cc0ed78b44d55a c506505ea77394bb5 cee768a5437632b97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ce54d2f1dc04824ba) (by decide) (by decide)

def c22b29b8427270d6a : Rule (edge cb7d79537a71dd113) :=
  labelled_rule cb7d79537a71dd113 c7517c4eb6b9365ab cee768a5437632b97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @ce54d2f1dc04824ba) (by decide) (by decide)

def ceedfdfd6141b3c8e : Rule (edge cb7d79537a71dd113) :=
  labelled_rule cb7d79537a71dd113 c483ef725bee35b2c c5621412ea5c38f06 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 9 (by exact @c76a96d370f46f300) (by exact @ce736c2b30c4ebdd2) (by decide) (by decide)

def cbaefc995ec21461a : Rule (edge c30b6afa63594e680) :=
  labelled_rule c30b6afa63594e680 c333a878e83ea8d96 c647b159ae297376e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @ccb29d983fef2c20c) (by decide) (by decide)

def cbadb775de7a5b7dc : Rule (edge c30b6afa63594e680) :=
  labelled_rule c30b6afa63594e680 cab09b8411fb99fe2 c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inl 4]).get
    7 4 (by exact @c30a81c0e10b8ef08) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

theorem s50cap (r t : ℕ) : s50cost r t≤0 := by
  have core : s50coreCost t≤0 := by unfold s50coreCost; omega
  by_cases enough : 3≤r+2*t+0
  · have fallback : max (s50coreCost t) (3-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s50cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def cc1b36db6deff2f6f : Rule (edge c6ff6860c2d07fded) :=
  labelled_rule c6ff6860c2d07fded c23c160a343dda29e c38a81b2aaa43159a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c641f2abd9de572d0) (by decide) (by decide)

def c7530253c04a872df : Rule (edge c6ff6860c2d07fded) :=
  labelled_rule c6ff6860c2d07fded c4781a4657d72e7b6 ce4a68a9733310c51 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c2cde82fa31b20292) (by decide) (by decide)

def c6d429717b5952c89 : Rule (edge c0ec309e09043e3c6) :=
  labelled_rule c0ec309e09043e3c6 c23c160a343dda29e cc4c9b5f48700e023 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c23a8348e60879da8) (by decide) (by decide)

theorem c8d75894df20300d5 : Universal (edge c13f3c88b10a63b7a) 10 :=
  combine_pieces c13f3c88b10a63b7a c248ddada01263ce9 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 1 (by exact @ccc45e9db06c39b10) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c6f4652e0b64b368c : Rule (edge cbfb7561320a49b1c) :=
  labelled_rule cbfb7561320a49b1c ce9a9fe1773e586bb ce4a68a9733310c51 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inr (.inl 8), .inr (.inl 9), .inl 2, .inl 3, .inl 4]).get
    8 13 (by exact @ce3ccd51c0f0b29af) (by exact @c2cde82fa31b20292) (by decide) (by decide)

def c5fe1948c165acc51 : Rule (edge c32b11e0acf1f62c9) :=
  labelled_rule c32b11e0acf1f62c9 c21d6b4b6e2e72874 ce4a68a9733310c51 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inr (.inl 8), .inr (.inl 9), .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c96a43e456a0e89a4) (by exact @c2cde82fa31b20292) (by decide) (by decide)

def cb56aa4017a9bab17 : Rule (edge c156335959141815c) :=
  labelled_rule c156335959141815c c66fe8c4eedcf99b7 ce4a68a9733310c51 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inr (.inl 8), .inr (.inl 9), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @c05e2d8f6662d9e7a) (by exact @c2cde82fa31b20292) (by decide) (by decide)

def c54c0f631e8f23018 : Rule (edge c5911d5864bf73737) :=
  labelled_rule c5911d5864bf73737 c333a878e83ea8d96 cc1e2d10e56b2b395 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 1, .inl 2]).get
    3 7 (by exact @c23283b870e88006f) (by exact @ca3d6560dfc3017c2) (by decide) (by decide)

def c631ae50f623ac52d : Rule (edge c5911d5864bf73737) :=
  labelled_rule c5911d5864bf73737 c0c8830b01f4936c6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    7 3 (by exact @c6e276d1a631c66fe) (by exact @c23283b870e88006f) (by decide) (by decide)

def c8b32fabfa8d19bf5 : Rule (edge c5911d5864bf73737) :=
  labelled_rule c5911d5864bf73737 c39922b1b82fd3bdd c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3]).get
    6 6 (by exact @c066a270a282d42d0) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cc57330c1b1b5712a : Rule (edge c8d50d4c9498fa99f) :=
  labelled_rule c8d50d4c9498fa99f c38dff00a0ae589bb cc1e2d10e56b2b395 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 6, .inl 7]).get
    9 7 (by exact @c00534cfb71356c44) (by exact @ca3d6560dfc3017c2) (by decide) (by decide)

def c07ebe844d9590145 : Rule (edge cde095661d1729f52) :=
  labelled_rule cde095661d1729f52 c8735045c801d4dbc cc1e2d10e56b2b395 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 5, .inl 6]).get
    7 7 (by exact @c08b64eecd094a918) (by exact @ca3d6560dfc3017c2) (by decide) (by decide)

def c3d65e1e29f0ff25b : Rule (edge cde095661d1729f52) :=
  labelled_rule cde095661d1729f52 c209f0734e3c996d2 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 6, .inl 7]).get
    11 6 (by exact @c67dfb5d5f1543f53) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c418fe648dc5124fc : Rule (edge cde095661d1729f52) :=
  labelled_rule cde095661d1729f52 c57f3352dc3794573 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8]).get
    12 3 (by exact @c118a95bb33053425) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc7ed8e3425104ac6 : Rule (edge c8274495e29ecdcee) :=
  labelled_rule c8274495e29ecdcee ccc3b6ef891e1ed5b cc1e2d10e56b2b395 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 7, .inl 8]).get
    11 7 (by exact @cad8ffad722f210f2) (by exact @ca3d6560dfc3017c2) (by decide) (by decide)

def c559158475fe633ef : Rule (edge c23e8fc911a043480) :=
  labelled_rule c23e8fc911a043480 cbcc6eda6ff1facfb c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5]).get
    7 4 (by exact @cc04ebe5e261e711d) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c898ca0a9d86cd777 : Rule (edge c23e8fc911a043480) :=
  labelled_rule c23e8fc911a043480 ccc3b6ef891e1ed5b c4781a4657d72e7b6 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inl 7, .inl 8]).get
    11 1 (by exact @cad8ffad722f210f2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c9f277cc37db5893e : Rule (edge c5779427ccc893a84) :=
  labelled_rule c5779427ccc893a84 c333a878e83ea8d96 c2ce652a708a92171 ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inr (.inl 3)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c15a1f88f01a04e65) (by decide) (by decide)

def cc808e1026aca1937 : Rule (edge c5779427ccc893a84) :=
  labelled_rule c5779427ccc893a84 c0c8830b01f4936c6 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inl 3, .inl 4, .inr (.inl 1)]).get
    7 2 (by exact @c6e276d1a631c66fe) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c132e107f3c05b0ae : Rule (edge c5779427ccc893a84) :=
  labelled_rule c5779427ccc893a84 c39922b1b82fd3bdd c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inl 2, .inl 3, .inr (.inl 2)]).get
    6 4 (by exact @c066a270a282d42d0) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c04bf58d83715040c : Rule (edge c3977dcc43dce80e1) :=
  labelled_rule c3977dcc43dce80e1 c333a878e83ea8d96 c40e250419898a2cf ([.inr (.inr ()), .inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inl 2, .inr (.inl 2)]).get
    3 3 (by exact @c23283b870e88006f) (by exact @c4c609de53844f53f) (by decide) (by decide)

def cd9808e42a89bc744 : Rule (edge c3977dcc43dce80e1) :=
  labelled_rule c3977dcc43dce80e1 c39922b1b82fd3bdd c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inr (.inl 1)]).get
    6 2 (by exact @c066a270a282d42d0) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c66d6a086c44f407f : Universal (edge c083dee2cdd950264) 13 :=
  LeafCertificates.relabel c083dee2cdd950264 ce4a68a9733310c51 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c2cde82fa31b20292) (by decide)

def c1c0163665749b91f : Rule (edge c2215c5544dec5b99) :=
  labelled_rule c2215c5544dec5b99 ccc3b6ef891e1ed5b c40e250419898a2cf ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8, .inr (.inl 2)]).get
    11 3 (by exact @cad8ffad722f210f2) (by exact @c4c609de53844f53f) (by decide) (by decide)

def cc3cb467ce794ea9f : Rule (edge c4970ec672f567328) :=
  labelled_rule c4970ec672f567328 cf4cb2d4b71c34f03 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 4 (by exact @cf75da169794cb338) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c280ccf26ced28644 : Rule (edge c4970ec672f567328) :=
  labelled_rule c4970ec672f567328 ccc3b6ef891e1ed5b c1fbf6d32ad0cb882 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inl 7, .inl 8]).get
    11 2 (by exact @cad8ffad722f210f2) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c7f2fe0d1107cd56f : PortOrder.Middle (edge cf5c54c5ec6446504) 16 3 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf5c54c5ec6446504) c3b9f811026f01dd6 16 3 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (9,0,false,0), (10,0,false,0), (4,2,true,0), (5,2,true,0), (6,2,true,0), (7,2,true,0), (8,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf5c54c5ec6446504) (edge c4781a4657d72e7b6) c3b9f811026f01dd6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c59aa28d45a0f063c : Universal (edge c3ac4052be41c0a96) 11 :=
  combine_pieces c3ac4052be41c0a96 c0afd10af4261cee5 ca62d18ca48b3dfa8 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 1, .inr 2]).get
    11 4 (by exact @cc46f3fb7b0b5e27a) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c959894c90d7d9636 : Rule (edge cf5a7b73e36b17cf4) :=
  labelled_rule cf5a7b73e36b17cf4 ccc3b6ef891e1ed5b c34c77c07615c167f ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 7, .inl 8, .inr (.inl 5), .inr (.inl 6)]).get
    11 11 (by exact @cad8ffad722f210f2) (by exact @c447d511931adee0e) (by decide) (by decide)

def ce1c6f2a0dcc6ab1b : Rule (edge cd4805e5ff359b553) :=
  labelled_rule cd4805e5ff359b553 c2b76e6bc52179ec0 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inr (.inl 3), .inr (.inl 4)]).get
    13 5 (by exact @cfa07d62bcbcac1d3) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c69317e589a479a09 : Rule (edge cd4805e5ff359b553) :=
  labelled_rule cd4805e5ff359b553 c38dff00a0ae589bb c34c77c07615c167f ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 6, .inl 7, .inr (.inl 5), .inr (.inl 6)]).get
    9 11 (by exact @c00534cfb71356c44) (by exact @c447d511931adee0e) (by decide) (by decide)

def c7b49f2a5d425be45 : Rule (edge cd4805e5ff359b553) :=
  labelled_rule cd4805e5ff359b553 c9c42a801501d6e64 c21d6b4b6e2e72874 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inr (.inl 4), .inr (.inl 5)]).get
    12 10 (by exact @cb852e87db0946666) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

theorem s51cap (r t : ℕ) : s51cost r t≤0 := by
  have core : s51coreCost t≤0 := by unfold s51coreCost; omega
  by_cases enough : 3≤r+2*t+0
  · have fallback : max (s51coreCost t) (3-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s51cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

def ca64473e8514e9596 : Rule (edge cbf5fe1dd095469af) :=
  labelled_rule cbf5fe1dd095469af c333a878e83ea8d96 c41b27247f46319a6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @c23283b870e88006f) (by exact @ce640daee8e642e8d) (by decide) (by decide)

def cab97ac5dc2cfcc13 : Rule (edge c17e6b90df7116276) :=
  labelled_rule c17e6b90df7116276 c318e866e782d32cc c41b27247f46319a6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1]).get
    2 9 (by exact @cdc2b1b079392c4a9) (by exact @ce640daee8e642e8d) (by decide) (by decide)

def c6aa370361e1e3e45 : Rule (edge c17e6b90df7116276) :=
  labelled_rule c17e6b90df7116276 c4038fb9b25c265fd c806bbdfebdc6313a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @cc859647e381ec0e8) (by decide) (by decide)

def c132bc31798866bcf : Rule (edge c73173a00077b5e25) :=
  labelled_rule c73173a00077b5e25 c4038fb9b25c265fd cd884565fe624e5d4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c9c05997e9442f251) (by decide) (by decide)

def c4316b05c39d2b670 : Rule (edge c73173a00077b5e25) :=
  labelled_rule c73173a00077b5e25 c4781a4657d72e7b6 c41b27247f46319a6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @ce640daee8e642e8d) (by decide) (by decide)

theorem c67ba475fa0fdb844 : Universal (edge c878620e7643a5dd2) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c878620e7643a5dd2) 24 _ R ht size
  intro U _ R ht size
  exact cdd5bb5273c992ed6.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ccc8ca2d1d7f9046d : Universal (edge cad497245035b6926) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cad497245035b6926) 26 _ R ht size
  intro U _ R ht size
  exact c099c228cadff2b4f.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c939eaa6c9bd3c504 : Universal (edge ce715d269622cd020) 13 :=
  combine_pieces ce715d269622cd020 c97fb34032ef61f7f c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @c6822acd566eea1a7) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem ce6571bbb16d35aa1 : Universal (edge c78fef8bea53a8bad) 13 :=
  combine_pieces c78fef8bea53a8bad c7f26bb9220e70106 cab549db1a7b68f25 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c8e194784b2c544c4) (by decide) (by decide)

theorem c701b9535fa3cf484 : PortOrder.Middle (edge c661bb283b3ac4261) 25 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c661bb283b3ac4261) c2a55627470107a28 25 11 15 {0}
    [(12,0,true,0), (1,0,false,0), (10,0,false,0), (2,1,true,0), (6,1,true,0), (11,10,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,0,true,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c661bb283b3ac4261) (edge c4781a4657d72e7b6) c2a55627470107a28 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3fab1be671ec014b : Universal (edge cea902f4cde8d0dfe) 16 :=
  combine_pieces cea902f4cde8d0dfe cab549db1a7b68f25 c920c1ae73cb5d2dc ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 10 (by exact @c8e194784b2c544c4) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

theorem caadab152a000a893 : Universal (edge cea80ed4ae483199a) 11 :=
  combine_pieces cea80ed4ae483199a c8a75f6f167b7ab45 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    11 2 (by exact @ccd7b8f2d858ca805) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem cf225ade3406f69c0 : Universal (edge cc79298e4328b3b10) 9 :=
  combine_pieces cc79298e4328b3b10 c3dcd9d8a3997b537 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @cef15c49437f331d7) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c0567256acef636e2 : Universal (edge cf737d49f53fd0dbc) 8 :=
  combine_pieces cf737d49f53fd0dbc c9a676aa73f923719 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    7 2 (by exact @c9410e44c447ca132) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def ca82924f4e268f5a8 : Rule (edge c5b75f3d84a4dda32) :=
  labelled_rule c5b75f3d84a4dda32 c333a878e83ea8d96 cc0210a3653060107 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 0, .inl 1, .inl 2]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c3e792fce5f08dc78) (by decide) (by decide)

def ced4ddf77ea2688fd : Rule (edge c20f0100bc684f287) :=
  labelled_rule c20f0100bc684f287 c333a878e83ea8d96 c213beb182f8afb67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c35b9125f096c0b56) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cbebb9a7a7fda8289 : PortOrder.Middle (edge c9b9e44c7b551d48d) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9b9e44c7b551d48d) c590f4b4084deab87 22 10 12 {9}
    [(0,9,false,0), (13,9,false,0), (2,0,true,0), (6,0,true,0), (3,2,true,0), (7,6,true,0), (4,3,false,0), (5,3,false,0), (8,7,false,0), (1,0,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9b9e44c7b551d48d) (edge c4781a4657d72e7b6) c590f4b4084deab87 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c15beef27f1f15917 : Universal (edge c87e765613c40d0fe) 9 :=
  combine_pieces c87e765613c40d0fe cab09b8411fb99fe2 c1c673f7df4c6e187 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 4 (by exact @c30a81c0e10b8ef08) (by exact @c2517a0107f3f2b6b) (by decide) (by decide)

def c7bd59ddb408c9f9d : Rule (edge cea9261e745a812cf) :=
  labelled_rule cea9261e745a812cf c333a878e83ea8d96 c9f3810b2c21a7dd8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c1c2db4d7e103ca7c) (by decide) (by decide)

theorem cb23943b8de263852 : Universal (edge ca6d80861453e8731) 11 :=
  combine_pieces ca6d80861453e8731 c5bc891bad26871e3 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c635bc5a0830b9f12) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c5495ea34dd80ae32 : Rule (edge cea9261e745a812cf) :=
  labelled_rule cea9261e745a812cf c1fbf6d32ad0cb882 cf8a697b464396f3e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 10 (by exact @cb9ea8b28f7e03af2) (by exact @c4d915ec883deb1be) (by decide) (by decide)

theorem c14f447736b825826 : PortOrder.Middle (edge c74980c6c5e72395b) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c74980c6c5e72395b) ca9be99d7aa7dc295 21 8 10 {8}
    [(0,8,true,0), (1,0,false,0), (5,0,false,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (12,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c74980c6c5e72395b) (edge c4781a4657d72e7b6) ca9be99d7aa7dc295 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c32ba3fd3d997b828 : PortOrder.Middle (edge cf27178c9514f53ca) 33 15 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf27178c9514f53ca) ce1818aa41ecf3b9a 33 15 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf27178c9514f53ca) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c522fbd8dc6ff1f51 : Rule (edge c7f0d9d41034f0264) :=
  labelled_rule c7f0d9d41034f0264 c1fbf6d32ad0cb882 c0248da69fc5a9110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @cb9ea8b28f7e03af2) (by exact @c69439f4bc417cc86) (by decide) (by decide)

theorem c3bf22d74aad4aa47 : Universal (edge c475eaac545415113) 15 :=
  combine_pieces c475eaac545415113 c235ccc78c61e4f57 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @ca3bcae9c1f5bbea2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c579d34202f6d6a7f : Rule (edge c3f3bc9d27c8e2997) :=
  labelled_rule c3f3bc9d27c8e2997 c4038fb9b25c265fd c9f3810b2c21a7dd8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inl 3]).get
    4 6 (by exact @cc08c759421f57f75) (by exact @c1c2db4d7e103ca7c) (by decide) (by decide)

def c47321d42b148a2e6 : Rule (edge c3f3bc9d27c8e2997) :=
  labelled_rule c3f3bc9d27c8e2997 c1fbf6d32ad0cb882 c00657bb1da235ff4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @cb9ea8b28f7e03af2) (by exact @cd0e498507b21be68) (by decide) (by decide)

theorem c0e0e4328a7f3167d : PortOrder.Middle (edge cc1537c63e42de6bf) 35 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc1537c63e42de6bf) c2d5a1d065baed4d5 35 16 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (12,0,false,0), (6,5,false,0), (10,9,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (4,2,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc1537c63e42de6bf) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c509c401410df964c : Rule (edge c83b7d2ef011c58c9) :=
  labelled_rule c83b7d2ef011c58c9 c1fbf6d32ad0cb882 cf75c1b1d9333c8e7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cb9ea8b28f7e03af2) (by exact @cc5161452e6f17836) (by decide) (by decide)

theorem c2f4503151abdb040 : Universal (edge c2acc9b1f04d33df4) 11 :=
  combine_pieces c2acc9b1f04d33df4 c7ee418bb889beef0 c1c673f7df4c6e187 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @cb03968306f208b9c) (by exact @c2517a0107f3f2b6b) (by decide) (by decide)

def c48e99616b1736b84 : Rule (edge c46e7c36033359cc1) :=
  labelled_rule c46e7c36033359cc1 c23c160a343dda29e c9f3810b2c21a7dd8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inl 3, .inl 4]).get
    5 6 (by exact @c3eac7d81e22cfc6b) (by exact @c1c2db4d7e103ca7c) (by decide) (by decide)

theorem cca4ce3fc58d2fed5 : PortOrder.Middle (edge c6bde2a3c2f7292dd) 23 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6bde2a3c2f7292dd) c5919b8e71e18d4dd 23 9 11 {9}
    [(0,9,true,0), (13,9,true,0), (2,0,false,0), (6,0,false,0), (3,2,false,0), (7,6,false,0), (4,3,true,0), (5,3,true,0), (8,7,true,0), (14,9,true,0), (1,0,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6bde2a3c2f7292dd) (edge c4781a4657d72e7b6) c5919b8e71e18d4dd {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc5b5504cee371d06 : Universal (edge c53cd90a8dddca066) 14 :=
  combine_pieces c53cd90a8dddca066 c52f71ffa3a6dcd08 c3c719c763a3ddec7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @c91e5ed3371108b31) (by decide) (by decide)

def c83ad745a903a5cf7 : Rule (edge cd2361e3a8679521f) :=
  labelled_rule cd2361e3a8679521f c506505ea77394bb5 cd1ce054706b212b5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c9609e04cfd3e4dd9) (by decide) (by decide)

def caba1c41db60c10bf : Rule (edge cd2361e3a8679521f) :=
  labelled_rule cd2361e3a8679521f c1fbf6d32ad0cb882 c2e6635948127d0b7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cb9ea8b28f7e03af2) (by exact @c11fdd9a1fb688b63) (by decide) (by decide)

def c898eb890a6f7657e : Rule (edge c052a29ac1a5d3e1f) :=
  labelled_rule c052a29ac1a5d3e1f c1fbf6d32ad0cb882 c31d17886ba6705b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 16 (by exact @cb9ea8b28f7e03af2) (by exact @cbcbf59c26279884c) (by decide) (by decide)

theorem c2141ac28bacf4936 : Universal (edge ce840327fde66e9c7) 9 :=
  combine_pieces ce840327fde66e9c7 c4bd3ec38832c2077 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2]).get
    8 3 (by exact @c486ab4988dcb52bc) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce9498b7ec3dd09ba : Rule (edge cfd88a044103c0d8e) :=
  labelled_rule cfd88a044103c0d8e c333a878e83ea8d96 c665753fee9467bca ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c9c4f7be761e70308) (by decide) (by decide)

def ca58f5ef07e86ac03 : Rule (edge c971c9f147fe976f1) :=
  labelled_rule c971c9f147fe976f1 c333a878e83ea8d96 c79eac624d9649660 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @ca937c2367d796ec5) (by decide) (by decide)

def cccef4495064fd81e : Rule (edge c971c9f147fe976f1) :=
  labelled_rule c971c9f147fe976f1 c506505ea77394bb5 c22c1946f893f2575 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c3056cfff26ddae97) (by decide) (by decide)

def cfa1c97eaf5b183cc : Rule (edge c212739109ee195e0) :=
  labelled_rule c212739109ee195e0 c333a878e83ea8d96 c75da4cf3b9d04d9d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @ca9cbab1207f1d0da) (by decide) (by decide)

theorem s59cap (r t : ℕ) : s59cost r t≤1 := by
  have core : s59coreCost t≤0 := by unfold s59coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s59coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s59cost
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

theorem c6443de7b5fd55bac : Universal (edge c787ff2052f75526e) 14 :=
  combine_pieces c787ff2052f75526e ca7041f2c8a3cbc40 c464b28a37bf718db ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 10 (by exact @c7ef576e8d13563da) (by exact @cdd0ed187a47e2b5c) (by decide) (by decide)

theorem cfcc49a2c40ca5492 : PortOrder.Middle (edge c4ab97407f2b5bf5f) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4ab97407f2b5bf5f) c424f9acb4ec67e69 33 11 17 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (11,9,true,0), (12,9,true,0), (14,13,false,0), (15,13,false,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4ab97407f2b5bf5f) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf48e09c87b8cbf43 : PortOrder.Middle (edge cadbe14d97df782b0) 24 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cadbe14d97df782b0) cd26178219da054ab 24 10 13 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (8,5,true,0), (12,5,true,0), (13,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cadbe14d97df782b0) (edge c4781a4657d72e7b6) cd26178219da054ab {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c534cad54fe2177f2 : Rule (edge cfe5216a590f46492) :=
  labelled_rule cfe5216a590f46492 c23c160a343dda29e caa9b670edd814cb1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 6 (by exact @c3eac7d81e22cfc6b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ce930779e2755660d : Rule (edge cfe5216a590f46492) :=
  labelled_rule cfe5216a590f46492 c506505ea77394bb5 caa9c9026b4083faf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c35cefc8f7d02a547) (by decide) (by decide)

def c60ca2f0317f7f19d : Rule (edge c14744918a1aa22a1) :=
  labelled_rule c14744918a1aa22a1 c23c160a343dda29e c36122221287cc780 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c5f21a2c93a67ceb1) (by decide) (by decide)

def cf299a84c57d8b0d6 : Rule (edge c351dbf15eb2370a5) :=
  labelled_rule c351dbf15eb2370a5 c23c160a343dda29e c0c0bdf5b0ff89431 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c3853a01911ff3775) (by decide) (by decide)

theorem c2518f81ebe9511e1 : PortOrder.Middle (edge c261ef798f2675bc6) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c261ef798f2675bc6) c6140a8330c2623d3 35 13 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (16,9,true,0), (14,13,false,0), (15,13,false,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c261ef798f2675bc6) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca7329cb19290541d : PortOrder.Middle (edge c535bb7b94bd2f8df) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c535bb7b94bd2f8df) c3658b7d1b4549b5d 26 12 14 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (12,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (13,5,true,0), (14,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c535bb7b94bd2f8df) (edge c4781a4657d72e7b6) c3658b7d1b4549b5d {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c28d6323b5851ed77 : Rule (edge c138fb6c82ec67adf) :=
  labelled_rule c138fb6c82ec67adf c610b7f39ce6e06a1 c36122221287cc780 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @c5f21a2c93a67ceb1) (by decide) (by decide)

def c05db7c0a19171b7d : Rule (edge c9f9a5f511a90b8ae) :=
  labelled_rule c9f9a5f511a90b8ae c610b7f39ce6e06a1 c0c0bdf5b0ff89431 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c3853a01911ff3775) (by decide) (by decide)

theorem c2bac9c93e592df6d : PortOrder.Middle (edge ce59e545e97fe43ac) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce59e545e97fe43ac) cbd536ac189ecf1db 37 15 19 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (17,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (14,13,false,0), (15,13,false,0), (18,9,true,0), (19,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce59e545e97fe43ac) (edge c4781a4657d72e7b6) cbd536ac189ecf1db {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cdab1012759ef74d0 : Rule (edge cbaf53b68b1c15915) :=
  labelled_rule cbaf53b68b1c15915 c8fc51f7eb37c7936 c36122221287cc780 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 14 (by exact @c9a42a21c55c730d0) (by exact @c5f21a2c93a67ceb1) (by decide) (by decide)

def cb61b769d17d426f7 : Rule (edge c7c15d4f70dcd273a) :=
  labelled_rule c7c15d4f70dcd273a c8fc51f7eb37c7936 c0c0bdf5b0ff89431 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c3853a01911ff3775) (by decide) (by decide)

theorem s60cap (r t : ℕ) : s60cost r t≤1 := by
  have core : s60coreCost t≤0 := by unfold s60coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s60coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s60cost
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

noncomputable def c4ebe7a60f78a54c0 : PortOrder.Rule (edge c3327957577f5c7a5) :=
  PortOrder.labelled c3327957577f5c7a5 (PortOrder.four 0 3 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cc7b2fc8f59b27a1d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cc7b2fc8f59b27a1d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c25a9037603b1b73b) (by exact @c7227043c9b76d235))
    c3ddd9d3b68e8d543 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3327957577f5c7a5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cc7b2fc8f59b27a1d c506505ea77394bb5) p)) (c3ddd9d3b68e8d543 e.1) (c3ddd9d3b68e8d543 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8fff97773411593d : PortOrder.Rule (edge c3327957577f5c7a5) :=
  PortOrder.labelled c3327957577f5c7a5 (PortOrder.four 2 0 8 0) (PortOrder.four 2 0 10 0) (PortOrder.four 10 0 10 0)
    (PortOrder.forests c318e866e782d32cc c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5) (PortOrder.four_bounds c318e866e782d32cc c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5 (by exact @cdc2b1b079392c4a9) (by exact @c7227043c9b76d235) (by exact @c40082feee941cce2) (by exact @c7227043c9b76d235))
    c4284a3332e9c14dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3327957577f5c7a5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c318e866e782d32cc c506505ea77394bb5 c773baf7adc296f32 c506505ea77394bb5) p)) (c4284a3332e9c14dc e.1) (c4284a3332e9c14dc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8608edeb561a10a7 : Universal (edge cbce3ef89b4bfbb32) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cbce3ef89b4bfbb32) 24 _ R ht size
  intro U _ R ht size
  exact ca888b54d4b4d40a5.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c98260c72e9b7ad2c : Universal (edge c006ccae94c73a2f8) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c006ccae94c73a2f8) 26 _ R ht size
  intro U _ R ht size
  exact c4f197f92eecb5a5e.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c33d8604fd36f8ba9 : Universal (edge c25aba550ec47c7db) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c25aba550ec47c7db) 30 _ R ht size
  intro U _ R ht size
  exact c3a8b612b29e940d7.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c4d225fafc5dfb351 : Universal (edge c180e0aa2381605e2) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c180e0aa2381605e2) 32 _ R ht size
  intro U _ R ht size
  exact cdd39ea55b72a6d6f.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c45ef03d8edbaf7ad : PortOrder.Middle (edge ce4400849230b537a) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce4400849230b537a) c424f9acb4ec67e69 33 11 17 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (15,13,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce4400849230b537a) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c104585b8008d3ef6 : PortOrder.Middle (edge c829443c5f035ec27) 24 11 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c829443c5f035ec27) cd26178219da054ab 24 11 13 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (12,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,false,0), (10,9,true,0), (3,2,true,0), (4,2,true,0), (11,9,true,0), (13,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c829443c5f035ec27) (edge c4781a4657d72e7b6) cd26178219da054ab {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc234d81ddde1e386 : Rule (edge c3e30a50faed50d9f) :=
  labelled_rule c3e30a50faed50d9f c23c160a343dda29e cf3c3a2fd95644579 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 13 (by exact @c3eac7d81e22cfc6b) (by exact @c2a20703efe88c003) (by decide) (by decide)

theorem caa0bfe6749c3bb42 : PortOrder.Middle (edge c82bf7c5afc4cb0f0) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c82bf7c5afc4cb0f0) c6140a8330c2623d3 35 13 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (15,13,true,0), (12,9,true,0), (16,9,true,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c82bf7c5afc4cb0f0) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccd9ba61f572cf432 : Rule (edge c86684ddf81912ae6) :=
  labelled_rule c86684ddf81912ae6 c610b7f39ce6e06a1 cf3c3a2fd95644579 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 13 (by exact @c3ce7e2d578d5b7e1) (by exact @c2a20703efe88c003) (by decide) (by decide)

theorem c358b0e5ca0bd9429 : PortOrder.Middle (edge c6ee203a25eebd495) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6ee203a25eebd495) cbd536ac189ecf1db 37 15 19 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,false,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (15,13,true,0), (17,9,true,0), (18,9,true,0), (19,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6ee203a25eebd495) (edge c4781a4657d72e7b6) cbd536ac189ecf1db {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9315cbff667d87a5 : Rule (edge c4aa233db3d24cd65) :=
  labelled_rule c4aa233db3d24cd65 c8fc51f7eb37c7936 cf3c3a2fd95644579 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 13 (by exact @c9a42a21c55c730d0) (by exact @c2a20703efe88c003) (by decide) (by decide)

theorem cafb31d5e7b4b05f2 : Universal (edge c659635ffe56ba946) 40 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c659635ffe56ba946) 40 _ R ht size
  intro U _ R ht size
  exact ceeeb3c146b3006d2.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def c0c41b76570a00c8c : PortOrder.Rule (edge c006bbd549b10d597) :=
  PortOrder.labelled c006bbd549b10d597 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c8e8309f8fbb5dc40 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c8e8309f8fbb5dc40 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cc477453f8cda689b) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c006bbd549b10d597.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c8e8309f8fbb5dc40 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s61cap (r t : ℕ) : s61cost r t≤1 := by
  have core : s61coreCost t≤0 := by unfold s61coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s61coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s61cost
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

theorem c2eb60c0084d8e981 : PortOrder.Middle (edge cb7f6356535de8b7c) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb7f6356535de8b7c) c45437ef1cb5c9657 29 9 15 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (14,13,false,0), (15,13,false,0), (7,6,false,0), (8,6,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb7f6356535de8b7c) (edge c4781a4657d72e7b6) c45437ef1cb5c9657 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cee19bd284c712902 : PortOrder.Middle (edge cd203d68462b6a519) 14 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd203d68462b6a519) c74570e20207e03b5 14 6 7 {2}
    [(0,2,false,0), (3,2,true,0), (1,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd203d68462b6a519) (edge c4781a4657d72e7b6) c74570e20207e03b5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2a78b54e2bee1085 : Rule (edge c68812359351b2baa) :=
  labelled_rule c68812359351b2baa cc23db31b4336bb77 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @c349682b24560db15) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf95f8006613e9c54 : PortOrder.Middle (edge ce4a907dec040f366) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce4a907dec040f366) c46161912065fad42 31 9 16 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (7,6,false,0), (8,6,false,0), (12,9,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce4a907dec040f366) (edge c4781a4657d72e7b6) c46161912065fad42 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2670fcc2d756fc28 : PortOrder.Middle (edge cd2e9bbc16c1ffafe) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd2e9bbc16c1ffafe) c0dbcb2991b605d0b 22 10 12 {5}
    [(0,5,false,0), (6,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,true,0), (10,9,false,0), (11,9,false,0), (3,2,false,0), (4,2,false,0), (7,5,true,0), (8,5,true,0), (12,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd2e9bbc16c1ffafe) (edge c4781a4657d72e7b6) c0dbcb2991b605d0b {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c93d2bff38981f16f : Rule (edge ce43eb8ab345a389c) :=
  labelled_rule ce43eb8ab345a389c c4038fb9b25c265fd cc1509bef98ba4390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c5ef40d599607f237) (by decide) (by decide)

theorem c9165d3f8455aacb8 : PortOrder.Middle (edge c61c948bc22cbf012) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c61c948bc22cbf012) c424f9acb4ec67e69 33 11 17 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (14,13,false,0), (15,13,false,0), (7,6,false,0), (8,6,false,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c61c948bc22cbf012) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf6070b795f634e87 : Rule (edge ce3b207055d6045f0) :=
  labelled_rule ce3b207055d6045f0 c23c160a343dda29e cc1509bef98ba4390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c5ef40d599607f237) (by decide) (by decide)

def c5ee01b569e302b54 : Rule (edge c6d22045f0fb2d881) :=
  labelled_rule c6d22045f0fb2d881 c23c160a343dda29e c0d58b0047afa316c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c937b1ad215f22fba) (by decide) (by decide)

theorem c6d3ee8941b74b149 : PortOrder.Middle (edge c58be9314cbfd3208) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c58be9314cbfd3208) c6140a8330c2623d3 35 13 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,false,0), (3,2,true,0), (4,2,true,0), (15,13,false,0), (7,6,false,0), (8,6,false,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c58be9314cbfd3208) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9208053fa9e043ac : Rule (edge c4412e8b2591babeb) :=
  labelled_rule c4412e8b2591babeb c610b7f39ce6e06a1 cc1509bef98ba4390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c5ef40d599607f237) (by decide) (by decide)

def c6e1983bce0365965 : Rule (edge c68a112f383ec1ee3) :=
  labelled_rule c68a112f383ec1ee3 c610b7f39ce6e06a1 c0d58b0047afa316c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c937b1ad215f22fba) (by decide) (by decide)

theorem cb677f83cdd00733d : PortOrder.Middle (edge cffe3bdfe7958e9e4) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cffe3bdfe7958e9e4) cbd536ac189ecf1db 37 15 19 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (17,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (18,9,true,0), (19,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cffe3bdfe7958e9e4) (edge c4781a4657d72e7b6) cbd536ac189ecf1db {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c53d89b459f789ac5 : Rule (edge c57840bf6360162ea) :=
  labelled_rule c57840bf6360162ea c8fc51f7eb37c7936 cc1509bef98ba4390 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @c5ef40d599607f237) (by decide) (by decide)

def cd14dd96d031126ba : Rule (edge cf1a80b391e4d7c5d) :=
  labelled_rule cf1a80b391e4d7c5d c8fc51f7eb37c7936 c0d58b0047afa316c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c937b1ad215f22fba) (by decide) (by decide)

theorem s62cap (r t : ℕ) : s62cost r t≤1 := by
  have core : s62coreCost t≤0 := by unfold s62coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s62coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s62cost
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

theorem c66aabfda8c17e306 : PortOrder.Middle (edge cf438b70d6d74118d) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf438b70d6d74118d) c0903213e508d9965 21 9 11 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (2,1,false,0), (6,5,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf438b70d6d74118d) (edge c4781a4657d72e7b6) c0903213e508d9965 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c391239b8e1da72d0 : PortOrder.Middle (edge c8012e6e40001c2fe) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8012e6e40001c2fe) c45437ef1cb5c9657 29 9 15 {9}
    [(0,9,false,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (15,13,true,0), (10,9,true,0), (7,6,false,0), (8,6,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8012e6e40001c2fe) (edge c4781a4657d72e7b6) c45437ef1cb5c9657 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c65a06a91f0f93586 : PortOrder.Middle (edge c3e3b19e489a7cd9f) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3e3b19e489a7cd9f) c2fd379789e3af6f1 20 9 11 {5}
    [(0,5,false,0), (6,5,true,0), (7,5,true,0), (1,0,true,0), (9,0,true,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3e3b19e489a7cd9f) (edge c4781a4657d72e7b6) c2fd379789e3af6f1 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ce13e785911b09c61 : Rule (edge cf0b68d36a94e39b8) :=
  labelled_rule cf0b68d36a94e39b8 c6908af8c87dfe9b6 c8436cd5ab7e67588 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 11 (by exact @cad6b16d14ebaaee9) (by exact @cd9a257c447c0be80) (by decide) (by decide)

theorem c6c85baeba6d62ba1 : PortOrder.Middle (edge c3bbe3aab7441f996) 31 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3bbe3aab7441f996) c46161912065fad42 31 10 16 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (15,13,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0), (12,9,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3bbe3aab7441f996) (edge c4781a4657d72e7b6) c46161912065fad42 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9b6a9f8fe60f2f7c : Universal (edge c4f9560cac8763813) 14 :=
  combine_pieces c4f9560cac8763813 c7f578606e729406e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @cb77041e96293f01a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cb06be3cc965bab52 : PortOrder.Middle (edge c91fabdf1e646cdb2) 33 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c91fabdf1e646cdb2) c424f9acb4ec67e69 33 12 17 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,true,0), (3,2,true,0), (4,2,true,0), (15,13,true,0), (7,6,false,0), (8,6,false,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c91fabdf1e646cdb2) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbd7c6333f36ba3a3 : PortOrder.Middle (edge c5157856d6d31fa6a) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5157856d6d31fa6a) c6140a8330c2623d3 35 14 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5157856d6d31fa6a) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c198199c3671d8f84 : PortOrder.Middle (edge c16bceedfd61d1d0d) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c16bceedfd61d1d0d) cbd536ac189ecf1db 37 16 19 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (17,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,false,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,true,0), (4,2,true,0), (7,6,false,0), (8,6,false,0), (18,9,true,0), (19,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c16bceedfd61d1d0d) (edge c4781a4657d72e7b6) cbd536ac189ecf1db {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c59f349766008cf00 : Rule (edge ce0e890f3635f5a20) :=
  labelled_rule ce0e890f3635f5a20 c8fc51f7eb37c7936 ceafdf31222d4dc6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 5 (by exact @c9a42a21c55c730d0) (by exact @c8d9217fbedab6f2f) (by decide) (by decide)

theorem c10920b4ddf72c88c : Universal (edge c3446c76a7ebf753b) 14 :=
  combine_pieces c3446c76a7ebf753b c014a5221047c15a2 ca8187bd67f96cef0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @cc8b27ec988f3f5f0) (by exact @cdd91e32f959088bd) (by decide) (by decide)

theorem s63cap (r t : ℕ) : s63cost r t≤1 := by
  have core : s63coreCost t≤0 := by unfold s63coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s63coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s63cost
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

noncomputable def c50ae57b7ebc2b884 : PortOrder.Rule (edge c27421a4b97358ed8) :=
  PortOrder.labelled c27421a4b97358ed8 (PortOrder.four 0 2 8 0) (PortOrder.four 0 2 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ca0efb24cf7dab243 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc ca0efb24cf7dab243 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cf4fcb45eacd2f88b) (by exact @c7227043c9b76d235))
    cea788df63c2b85d5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c27421a4b97358ed8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc ca0efb24cf7dab243 c506505ea77394bb5) p)) (cea788df63c2b85d5 e.1) (cea788df63c2b85d5 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ccd795b73dd3cfb12 : PortOrder.Middle (edge c5fa1f39b61fb5ab4) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5fa1f39b61fb5ab4) c45437ef1cb5c9657 29 9 15 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5fa1f39b61fb5ab4) (edge c4781a4657d72e7b6) c45437ef1cb5c9657 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c10f7fe08b2bd4ef8 : PortOrder.Middle (edge c9905e98c4b45871a) 22 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9905e98c4b45871a) c2bdf218820576914 22 8 11 {6}
    [(0,6,false,0), (7,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9905e98c4b45871a) (edge c4781a4657d72e7b6) c2bdf218820576914 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c683ccdc9c0e613fb : PortOrder.Middle (edge c25e990ea1219471b) 16 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c25e990ea1219471b) c04b772918df5acc4 16 6 8 {3}
    [(0,3,false,0), (4,3,true,0), (1,0,true,0), (2,0,true,0), (7,0,true,0), (8,7,false,0), (9,7,false,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c25e990ea1219471b) (edge c4781a4657d72e7b6) c04b772918df5acc4 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdaced28abdb4b7c9 : Universal (edge cba6782b82ca3e4bc) 9 :=
  combine_pieces cba6782b82ca3e4bc c39922b1b82fd3bdd cf417885147281d3b ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c2ee88236f3f73a0a) (by decide) (by decide)

theorem c75c59e19ac6e26d9 : Universal (edge c66d2fc24682edb5f) 10 :=
  combine_pieces c66d2fc24682edb5f c4be518ce6c2676cb c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @c4e3e8cfaec9787c5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c50a659526b21c17b : PortOrder.Middle (edge c0ffe3baf5b4eb90e) 31 9 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0ffe3baf5b4eb90e) c46161912065fad42 31 9 16 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (12,9,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0ffe3baf5b4eb90e) (edge c4781a4657d72e7b6) c46161912065fad42 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c31e336132c5aa7a1 : PortOrder.Middle (edge c3d7dd182f390a283) 24 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3d7dd182f390a283) c16526c901f905dd8 24 8 12 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (9,6,true,0), (13,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3d7dd182f390a283) (edge c4781a4657d72e7b6) c16526c901f905dd8 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdaee973ac2d807d5 : Universal (edge c7675cda4abb84be0) 13 :=
  combine_pieces c7675cda4abb84be0 c7f26bb9220e70106 c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

theorem cdd430590421e7550 : PortOrder.Middle (edge c59e32388179f49bf) 33 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c59e32388179f49bf) c424f9acb4ec67e69 33 11 17 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c59e32388179f49bf) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf9f78ecc8fe1d525 : PortOrder.Middle (edge c18c0af3bf09e3320) 26 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge c18c0af3bf09e3320) c4406041bcbf218b5 26 10 13 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (13,6,true,0), (14,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c18c0af3bf09e3320) (edge c4781a4657d72e7b6) c4406041bcbf218b5 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0947c4af3874ea59 : Universal (edge c4b145fa15b3d52c5) 14 :=
  combine_pieces c4b145fa15b3d52c5 c7517c4eb6b9365ab c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

def c428ddb41def9617d : Rule (edge c5b4921c580cf1637) :=
  labelled_rule c5b4921c580cf1637 c23c160a343dda29e c5eaf0ad9fad65f84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 16 (by exact @c3eac7d81e22cfc6b) (by exact @cdceb848094bfca27) (by decide) (by decide)

theorem ce8965cae8ace156a : PortOrder.Middle (edge c2bbec55985ee7ffa) 35 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2bbec55985ee7ffa) c6140a8330c2623d3 35 13 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,false,0), (15,13,false,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2bbec55985ee7ffa) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2afda5aa95748c67 : PortOrder.Middle (edge cef4b32c279345c57) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cef4b32c279345c57) cc8352f7bfa550192 28 12 14 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (13,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (14,6,true,0), (15,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cef4b32c279345c57) (edge c4781a4657d72e7b6) cc8352f7bfa550192 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9b9e39492b3a9284 : Universal (edge cef74f72cdc39c3a3) 15 :=
  combine_pieces cef74f72cdc39c3a3 c69d8d0d152c89ee5 c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

def ca50c5e926450eba0 : Rule (edge cf684dc7788524fbe) :=
  labelled_rule cf684dc7788524fbe c610b7f39ce6e06a1 c5eaf0ad9fad65f84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 16 (by exact @c3ce7e2d578d5b7e1) (by exact @cdceb848094bfca27) (by decide) (by decide)

theorem c9346db107483d26a : PortOrder.Middle (edge cd030d8c732312af1) 31 14 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd030d8c732312af1) c8f78a10401722df6 31 14 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,13,true,0), (15,13,true,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd030d8c732312af1) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfcb92c5682cc0dea : PortOrder.Middle (edge ce31984ca6c428949) 23 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce31984ca6c428949) cc1881b73bae0dc75 23 9 12 {6}
    [(0,6,false,0), (7,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (8,6,true,0), (9,6,true,0), (13,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce31984ca6c428949) (edge c4781a4657d72e7b6) cc1881b73bae0dc75 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6b44e65869e2ac2a : PortOrder.Middle (edge c8736787905f80a64) 14 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8736787905f80a64) ccd18909e522a2841 14 6 8 {2}
    [(0,2,false,0), (9,2,false,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (1,0,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8736787905f80a64) (edge c4781a4657d72e7b6) ccd18909e522a2841 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2b94286c48fc80b4 : Rule (edge cd8f814d2fd1827e3) :=
  labelled_rule cd8f814d2fd1827e3 c506505ea77394bb5 c3c20389219e32a13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c559803b87cacc065) (by decide) (by decide)

def c38dad907a4f7d561 : Rule (edge cd8f814d2fd1827e3) :=
  labelled_rule cd8f814d2fd1827e3 c333a878e83ea8d96 cce5f57d04f31530a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c80b6f7baed8355ee) (by decide) (by decide)

theorem c263eada6c1276a4d : PortOrder.Middle (edge c710094857df83c66) 22 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c710094857df83c66) c0dbcb2991b605d0b 22 9 11 {5}
    [(0,5,true,0), (12,5,true,0), (1,0,false,0), (9,0,false,0), (2,1,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c710094857df83c66) (edge c4781a4657d72e7b6) c0dbcb2991b605d0b {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2f78b3c5e541555f : Rule (edge c710094857df83c66) :=
  labelled_rule c710094857df83c66 c6908af8c87dfe9b6 cf3dc52c31c874712 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 12 (by exact @cad6b16d14ebaaee9) (by exact @cd4907061754bfdd4) (by decide) (by decide)

theorem cc79d893e966dcd66 : PortOrder.Middle (edge c7f1f3846ce97174d) 33 15 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7f1f3846ce97174d) ce1818aa41ecf3b9a 33 15 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (17,9,false,0), (14,13,true,0), (15,13,true,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7f1f3846ce97174d) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c76590ce1daeb307e : PortOrder.Middle (edge ccb96d07aacf16541) 24 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccb96d07aacf16541) cfc6d019b577b360b 24 8 13 {6}
    [(0,6,false,0), (7,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (8,6,true,0), (9,6,true,0), (14,6,true,0), (13,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccb96d07aacf16541) (edge c4781a4657d72e7b6) cfc6d019b577b360b {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb305275bcc01edc8 : Universal (edge c1e7272c96cab6e61) 14 :=
  combine_pieces c1e7272c96cab6e61 ca282e1e1c9e3dbd2 c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

def c190230b336941073 : Rule (edge c130e03f89ddf4a98) :=
  labelled_rule c130e03f89ddf4a98 c4038fb9b25c265fd cce5f57d04f31530a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c80b6f7baed8355ee) (by decide) (by decide)

def c4a48025c25d89bba : Rule (edge c130e03f89ddf4a98) :=
  labelled_rule c130e03f89ddf4a98 c506505ea77394bb5 cdc398a7b494b2ed0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ce8ac899ad691e13d) (by decide) (by decide)

theorem ca997e7a5bba9e67c : PortOrder.Middle (edge cadc0693998f63fc5) 35 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cadc0693998f63fc5) c2d5a1d065baed4d5 35 16 21 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (17,9,false,0), (18,9,false,0), (14,13,true,0), (15,13,true,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cadc0693998f63fc5) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c94eb3f356436f6f0 : PortOrder.Middle (edge c020369e62054396b) 26 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c020369e62054396b) c183f380e9a36411d 26 10 14 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,3,false,0), (5,3,false,0), (9,6,true,0), (14,6,true,0), (15,6,true,0), (13,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c020369e62054396b) (edge c4781a4657d72e7b6) c183f380e9a36411d {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c73b0b965acb9eaa7 : Universal (edge ce2370f8d57e2c1ef) 15 :=
  combine_pieces ce2370f8d57e2c1ef c7ee418bb889beef0 c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

theorem cd72a51de215a6307 : Universal (edge c2ffba145fcde2e20) 16 :=
  combine_pieces c2ffba145fcde2e20 c5eaf0ad9fad65f84 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    16 1 (by exact @cdceb848094bfca27) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c1ba53a731c3d11a6 : PortOrder.Middle (edge c39c22d39af488b2e) 25 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c39c22d39af488b2e) cca7161faae6e9513 25 11 15 {3}
    [(2,3,true,0), (4,3,true,0), (0,2,true,0), (1,0,false,0), (6,0,false,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,10,true,0), (5,3,true,0), (13,6,true,0), (14,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c39c22d39af488b2e) (edge c4781a4657d72e7b6) cca7161faae6e9513 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c33830a7927d6ece0 : Rule (edge c488917f470c49eef) :=
  labelled_rule c488917f470c49eef c333a878e83ea8d96 c4469407df8c75129 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cb2f83ade5197e711) (by decide) (by decide)

def c5a5dae9b3f5585c5 : Rule (edge c488917f470c49eef) :=
  labelled_rule c488917f470c49eef c506505ea77394bb5 c5b615ec0f1fa707d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c01eea3afafba0e0f) (by decide) (by decide)

theorem c56523b991f8cc3a3 : PortOrder.Middle (edge c153b3d2def4c6c1f) 26 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c153b3d2def4c6c1f) c3996d74ac5c38a12 26 11 15 {3}
    [(2,3,true,0), (0,2,true,0), (1,0,false,0), (6,0,false,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (15,6,false,0), (11,10,true,0), (12,10,true,0), (4,3,true,0), (5,3,true,0), (13,6,true,0), (14,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c153b3d2def4c6c1f) (edge c4781a4657d72e7b6) c3996d74ac5c38a12 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ced141201e507847e : Universal (edge c94d9b352f29f7163) 15 :=
  combine_pieces c94d9b352f29f7163 c2be4a491bcf37cda c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

theorem c9f04a955450318ef : Universal (edge c378c1f1422d302ec) 10 :=
  combine_pieces c378c1f1422d302ec c2888bcf6e6f18c01 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1]).get
    10 2 (by exact @c4efb2e506fc0d29c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c692cb8f4af47250c : Rule (edge c15d7ad179ad51b12) :=
  labelled_rule c15d7ad179ad51b12 c506505ea77394bb5 c5085bc0512a5bb9a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c5e0b772ea3aaed8a) (by decide) (by decide)

theorem c53e6bcb12f5cf328 : Universal (edge c0825bc8ca1e7fc5d) 16 :=
  combine_pieces c0825bc8ca1e7fc5d c5eaf0ad9fad65f84 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    16 2 (by exact @cdceb848094bfca27) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cb2f5807b3b390a06 : PortOrder.Middle (edge cf24b2edfa8e06b58) 27 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf24b2edfa8e06b58) c183f380e9a36411d 27 12 15 {6}
    [(0,6,true,0), (13,6,true,0), (14,6,true,0), (15,6,true,0), (1,0,false,0), (2,0,false,0), (10,0,false,0), (3,2,false,0), (11,10,true,0), (12,10,true,0), (4,3,true,0), (5,3,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf24b2edfa8e06b58) (edge c4781a4657d72e7b6) c183f380e9a36411d {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c227fad173645c6a0 : Universal (edge c4d5a4a9d8a77ad77) 15 :=
  combine_pieces c4d5a4a9d8a77ad77 cdc02e8a138f99634 c2e9b5fd03f6d96d6 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca56b91a581e8b1a1) (by exact @c1b85e4e5df010a65) (by decide) (by decide)

theorem c34ddf492e1d2eb75 : Universal (edge c32d8ff5e4ccb80ea) 16 :=
  combine_pieces c32d8ff5e4ccb80ea c5eaf0ad9fad65f84 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @cdceb848094bfca27) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c4847f0925e820a88 : PortOrder.Middle (edge c0f4d735e87830fcd) 23 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0f4d735e87830fcd) c0282801cc1274d07 23 8 11 {5}
    [(0,5,true,0), (1,0,false,0), (9,0,false,0), (2,1,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (12,5,true,0), (13,5,true,0), (14,5,true,0), (6,5,false,0), (7,5,false,0), (8,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0f4d735e87830fcd) (edge c4781a4657d72e7b6) c0282801cc1274d07 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c824f60efa8cfd31e : Universal (edge c5025992f73177576) 12 :=
  combine_pieces c5025992f73177576 cc1509bef98ba4390 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @c5ef40d599607f237) (by exact @c23283b870e88006f) (by decide) (by decide)

def c7b0f27f5fd53aa2d : Rule (edge c6cfb2477c1e0799d) :=
  labelled_rule c6cfb2477c1e0799d c333a878e83ea8d96 cdfadbcff45dc3a9b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cbd8d9a1d28866673) (by decide) (by decide)

theorem s64cap (r t : ℕ) : s64cost r t≤1 := by
  have core : s64coreCost t≤0 := by unfold s64coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s64coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s64cost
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

theorem ca830a34b29412389 : PortOrder.Middle (edge c625e8cfaee36c67e) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c625e8cfaee36c67e) c0b93d3bb2065d7fd 21 9 10 {0}
    [(1,0,false,0), (5,0,false,0), (9,0,false,0), (2,1,false,0), (6,5,false,0), (3,2,true,0), (4,2,true,0), (7,6,true,0), (8,6,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c625e8cfaee36c67e) (edge c4781a4657d72e7b6) c0b93d3bb2065d7fd {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4b20ed52e0a2ad1c : Universal (edge c2a4265dec4843ede) 8 :=
  combine_pieces c2a4265dec4843ede c7d1e23e8d6bdaf5b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5]).get
    8 2 (by exact @c6045d12d305a4899) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cb218424a9e131eee : Rule (edge c16b81b85ff11cbcd) :=
  labelled_rule c16b81b85ff11cbcd c6908af8c87dfe9b6 ceafdf31222d4dc6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cad6b16d14ebaaee9) (by exact @c8d9217fbedab6f2f) (by decide) (by decide)

theorem c92fac98e1edabab0 : PortOrder.Middle (edge cffd6493fe8f03b74) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cffd6493fe8f03b74) c45437ef1cb5c9657 29 9 15 {9}
    [(0,9,false,0), (10,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (11,9,true,0), (12,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cffd6493fe8f03b74) (edge c4781a4657d72e7b6) c45437ef1cb5c9657 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c75dc390fb13c2111 : PortOrder.Middle (edge cef04f940ef508a86) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cef04f940ef508a86) c2bdf218820576914 22 10 11 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (11,10,true,0), (4,3,false,0), (5,3,false,0), (12,10,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cef04f940ef508a86) (edge c4781a4657d72e7b6) c2bdf218820576914 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c80c0630527749062 : Rule (edge c6809d98803a61dc5) :=
  labelled_rule c6809d98803a61dc5 c333a878e83ea8d96 c7d1e23e8d6bdaf5b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c6045d12d305a4899) (by decide) (by decide)

theorem ca62714a00c413958 : PortOrder.Middle (edge c359999a072c16c24) 31 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c359999a072c16c24) c46161912065fad42 31 10 16 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (12,9,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c359999a072c16c24) (edge c4781a4657d72e7b6) c46161912065fad42 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb9f5b52a1841bb79 : Rule (edge c5db17977e89b8b95) :=
  labelled_rule c5db17977e89b8b95 c4038fb9b25c265fd c7d1e23e8d6bdaf5b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c6045d12d305a4899) (by decide) (by decide)

def c18ceb043af06d806 : Rule (edge c5db17977e89b8b95) :=
  labelled_rule c5db17977e89b8b95 c506505ea77394bb5 c7f578606e729406e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb77041e96293f01a) (by decide) (by decide)

def c58cd809a7f618756 : Rule (edge c5db17977e89b8b95) :=
  labelled_rule c5db17977e89b8b95 c318e866e782d32cc cd94353972522695a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 12 (by exact @cdc2b1b079392c4a9) (by exact @cba2842b6c4153e2c) (by decide) (by decide)

theorem cf8d03c97697a87d9 : PortOrder.Middle (edge c2900d0e6ca7241d7) 33 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2900d0e6ca7241d7) c424f9acb4ec67e69 33 12 17 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (16,9,true,0), (17,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2900d0e6ca7241d7) (edge c4781a4657d72e7b6) c424f9acb4ec67e69 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c77b6023098218c0a : Rule (edge c10e8de37162024e6) :=
  labelled_rule c10e8de37162024e6 c23c160a343dda29e c7d1e23e8d6bdaf5b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c6045d12d305a4899) (by decide) (by decide)

theorem ce8ed8ec96a315784 : PortOrder.Middle (edge c861feedc0a373afa) 35 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c861feedc0a373afa) c6140a8330c2623d3 35 14 18 {9}
    [(0,9,false,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (16,9,true,0), (1,0,true,0), (5,0,true,0), (13,0,true,0), (2,1,true,0), (6,5,true,0), (14,13,true,0), (15,13,true,0), (3,2,false,0), (4,2,false,0), (7,6,false,0), (8,6,false,0), (17,9,true,0), (18,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c861feedc0a373afa) (edge c4781a4657d72e7b6) c6140a8330c2623d3 {9} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4d9bc82a44f57599 : Universal (edge cda50d701eeacb210) 12 :=
  combine_pieces cda50d701eeacb210 c69d8d0d152c89ee5 cdcf5ca9da29f047a ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inl 4, .inl 5, .inl 6]).get
    12 5 (by exact @cc9f72d394a53c4be) (by exact @c74cb109414262532) (by decide) (by decide)

def c811acf3627292ee4 : Rule (edge c54f7c4d6ea5a0e5c) :=
  labelled_rule c54f7c4d6ea5a0e5c c610b7f39ce6e06a1 c7d1e23e8d6bdaf5b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @c6045d12d305a4899) (by decide) (by decide)

theorem c36222b22cf8f0ec8 : PortOrder.Middle (edge c1b8960647ebf9d3c) 31 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1b8960647ebf9d3c) c8f78a10401722df6 31 14 19 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,13,false,0), (15,13,false,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1b8960647ebf9d3c) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c00a508c234aa40ee : PortOrder.Middle (edge ccfe7126c50f6cdc7) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccfe7126c50f6cdc7) cc1881b73bae0dc75 22 10 12 {6}
    [(0,6,false,0), (7,6,true,0), (13,6,false,0), (1,0,true,0), (2,0,true,0), (10,0,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (11,10,true,0), (12,10,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccfe7126c50f6cdc7) (edge c4781a4657d72e7b6) cc1881b73bae0dc75 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c08849db57d747eb1 : Rule (edge c1779cf2add7a2420) :=
  labelled_rule c1779cf2add7a2420 c333a878e83ea8d96 c8dd17d7cfb1ddff9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cf9f08913b4d04cd5) (by decide) (by decide)

def c1c24e5e204372a0c : Rule (edge cd88bcbee2f93c75f) :=
  labelled_rule cd88bcbee2f93c75f c333a878e83ea8d96 c4fd3baf1e09c7347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c8d992f94f161e4ca) (by decide) (by decide)

def c2ef83b1fce2c6682 : Rule (edge caa3a0658c6c9e5c6) :=
  labelled_rule caa3a0658c6c9e5c6 c318e866e782d32cc c4fd3baf1e09c7347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @cdc2b1b079392c4a9) (by exact @c8d992f94f161e4ca) (by decide) (by decide)

def ce8cc327f07d54862 : Rule (edge c3ff13f48ddb14382) :=
  labelled_rule c3ff13f48ddb14382 c4781a4657d72e7b6 c4fd3baf1e09c7347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @cd06fbaed28e3fe49) (by exact @c8d992f94f161e4ca) (by decide) (by decide)

def c014041c9c255080c : Rule (edge c3ff13f48ddb14382) :=
  labelled_rule c3ff13f48ddb14382 c506505ea77394bb5 cadc0969fbb94c103 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c1a7f8c911d30f77d) (by decide) (by decide)

def c7075e5154a8d8e24 : Rule (edge c3ff13f48ddb14382) :=
  labelled_rule c3ff13f48ddb14382 c318e866e782d32cc c659d18634b9d0ee3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4)]).get
    2 5 (by exact @cdc2b1b079392c4a9) (by exact @c671101d02b5d5548) (by decide) (by decide)

def cce936aa8d9818a3a : Rule (edge cd88bcbee2f93c75f) :=
  labelled_rule cd88bcbee2f93c75f c318e866e782d32cc cf8a697b464396f3e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @c4d915ec883deb1be) (by decide) (by decide)

def c4768af4222d703eb : Rule (edge c1779cf2add7a2420) :=
  labelled_rule c1779cf2add7a2420 c318e866e782d32cc c5bc891bad26871e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c635bc5a0830b9f12) (by decide) (by decide)

theorem c31f6c24f528256a5 : PortOrder.Middle (edge c1df1d61625bfd064) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1df1d61625bfd064) c02c93e16aec02bb1 20 9 12 {5}
    [(0,5,false,0), (6,5,true,0), (12,5,false,0), (1,0,true,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (9,0,true,0), (10,9,true,0), (11,9,true,0), (7,5,true,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1df1d61625bfd064) (edge c4781a4657d72e7b6) c02c93e16aec02bb1 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c03818b8e5dedb54e : PortOrder.Middle (edge cabd6a5deeffa83ba) 33 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cabd6a5deeffa83ba) ce1818aa41ecf3b9a 33 15 20 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (17,9,false,0), (14,13,false,0), (15,13,false,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cabd6a5deeffa83ba) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c01a571dad838e58c : Rule (edge cff0e4ea03c999948) :=
  labelled_rule cff0e4ea03c999948 c4038fb9b25c265fd c8dd17d7cfb1ddff9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cf9f08913b4d04cd5) (by decide) (by decide)

def c48da454111604425 : Rule (edge cdcfa815dbd197dde) :=
  labelled_rule cdcfa815dbd197dde c4038fb9b25c265fd c4fd3baf1e09c7347 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 6 (by exact @cc08c759421f57f75) (by exact @c8d992f94f161e4ca) (by decide) (by decide)

def cc71355c3b71ca446 : Rule (edge cdcfa815dbd197dde) :=
  labelled_rule cdcfa815dbd197dde c318e866e782d32cc c00657bb1da235ff4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 12 (by exact @cdc2b1b079392c4a9) (by exact @cd0e498507b21be68) (by decide) (by decide)

def c218e6f28de63ba95 : Rule (edge cff0e4ea03c999948) :=
  labelled_rule cff0e4ea03c999948 c318e866e782d32cc c0248da69fc5a9110 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @cdc2b1b079392c4a9) (by exact @c69439f4bc417cc86) (by decide) (by decide)

theorem c96840934b6683a9f : PortOrder.Middle (edge c53ae8c6b386c16cd) 35 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c53ae8c6b386c16cd) c2d5a1d065baed4d5 35 16 20 {2}
    [(1,2,true,0), (3,2,true,0), (0,1,true,0), (5,0,false,0), (9,0,false,0), (13,0,false,0), (6,5,false,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (17,9,false,0), (18,9,false,0), (14,13,false,0), (15,13,false,0), (7,6,true,0), (8,6,true,0), (4,2,true,0), (16,9,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c53ae8c6b386c16cd) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9ce83af3547c75d8 : Rule (edge c98e11da9736924cf) :=
  labelled_rule c98e11da9736924cf c23c160a343dda29e c8dd17d7cfb1ddff9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @cf9f08913b4d04cd5) (by decide) (by decide)

def c456f2656c275e62c : Rule (edge c98e11da9736924cf) :=
  labelled_rule c98e11da9736924cf c318e866e782d32cc cf75c1b1d9333c8e7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cdc2b1b079392c4a9) (by exact @cc5161452e6f17836) (by decide) (by decide)

theorem c2f09a7448301a85e : PortOrder.Middle (edge ccf7ae0d06ddd30a4) 22 10 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccf7ae0d06ddd30a4) c93e1a32ffd006546 22 10 13 {6}
    [(0,6,false,0), (13,6,false,0), (14,6,false,0), (1,0,true,0), (2,0,true,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (10,0,true,0), (11,10,true,0), (12,10,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccf7ae0d06ddd30a4) (edge c4781a4657d72e7b6) c93e1a32ffd006546 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6a379c850457430d : Rule (edge c4428b0f6eb45d3e1) :=
  labelled_rule c4428b0f6eb45d3e1 c333a878e83ea8d96 cfdec669ec36d51ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c389939a9d3299b00) (by decide) (by decide)

def c51938141cd7196e2 : Rule (edge cdd7ee805be353c3b) :=
  labelled_rule cdd7ee805be353c3b c318e866e782d32cc cfdec669ec36d51ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @c389939a9d3299b00) (by decide) (by decide)

theorem ca392a99fb1a88fbd : PortOrder.Middle (edge c5647075736070255) 12 5 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5647075736070255) c9521abfaa0da19ff 12 5 7 {4}
    [(0,4,false,0), (2,0,true,0), (7,2,false,0), (8,2,false,0), (1,0,true,0), (5,4,true,0), (6,4,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5647075736070255) (edge c4781a4657d72e7b6) c9521abfaa0da19ff {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccd8488751fa6878a : Universal (edge c519ee6d2050dffad) 8 :=
  combine_pieces c519ee6d2050dffad c20fc357fe67f490b ca8187bd67f96cef0 ([.inr 0, .inl 0, .inl 1, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3]).get
    5 4 (by exact @c0e834b2cc3183713) (by exact @cdd91e32f959088bd) (by decide) (by decide)

def c9b83805d641727d4 : Rule (edge c86143e4ea97c59c4) :=
  labelled_rule c86143e4ea97c59c4 c4781a4657d72e7b6 cfdec669ec36d51ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @c389939a9d3299b00) (by decide) (by decide)

def cd3921ea33145537f : Rule (edge c86143e4ea97c59c4) :=
  labelled_rule c86143e4ea97c59c4 c506505ea77394bb5 c88e96125ca056100 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c7f9167af7ca7f251) (by decide) (by decide)

def c2d613149ebbc9ed4 : Rule (edge c4428b0f6eb45d3e1) :=
  labelled_rule c4428b0f6eb45d3e1 c318e866e782d32cc c0414bc8913afa25c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 6), .inr (.inl 7)]).get
    2 13 (by exact @cdc2b1b079392c4a9) (by exact @cb24b38a21818febe) (by decide) (by decide)

def c31acd4f0ea16bf8c : Rule (edge caf613700b0898579) :=
  labelled_rule caf613700b0898579 c318e866e782d32cc c2e6635948127d0b7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @c11fdd9a1fb688b63) (by decide) (by decide)

def c91d4e74b692d3732 : Rule (edge cb0f968c60096dc3f) :=
  labelled_rule cb0f968c60096dc3f c318e866e782d32cc c31d17886ba6705b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cbcbf59c26279884c) (by decide) (by decide)

theorem s65cap (r t : ℕ) : s65cost r t≤1 := by
  have core : s65coreCost t≤0 := by unfold s65coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s65coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s65cost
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

noncomputable def c8a3cba1b3b835a0c : PortOrder.Rule (edge c636f4c9ca02a77ed) :=
  PortOrder.labelled c636f4c9ca02a77ed (PortOrder.four 0 4 6 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c6f5b1766a18fc990 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c6f5b1766a18fc990 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cc959cc3487e55d2f) (by exact @c7227043c9b76d235))
    c8e6ff49412eb517b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c636f4c9ca02a77ed.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c6f5b1766a18fc990 c506505ea77394bb5) p)) (c8e6ff49412eb517b e.1) (c8e6ff49412eb517b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce145c173f933b4be : PortOrder.Rule (edge ca5c1abfaf4d6934d) :=
  PortOrder.labelled ca5c1abfaf4d6934d (PortOrder.four 0 4 7 0) (PortOrder.four 0 4 8 0) (PortOrder.four 0 11 8 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c1455d859585dcebc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c1455d859585dcebc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c98fecefa9ca8977c) (by exact @c7227043c9b76d235))
    c7abdbb7e684c7de2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca5c1abfaf4d6934d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c1455d859585dcebc c506505ea77394bb5) p)) (c7abdbb7e684c7de2 e.1) (c7abdbb7e684c7de2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd856c7b11940547b : PortOrder.Rule (edge c9cff99eb72d2ba15) :=
  PortOrder.labelled c9cff99eb72d2ba15 (PortOrder.four 0 4 8 0) (PortOrder.four 0 4 9 0) (PortOrder.four 0 12 9 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c7fd8e6cc023d97a4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c7fd8e6cc023d97a4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c566682f05ac16d0e) (by exact @c7227043c9b76d235))
    c5e046d14cb6bc64b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9cff99eb72d2ba15.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c7fd8e6cc023d97a4 c506505ea77394bb5) p)) (c5e046d14cb6bc64b e.1) (c5e046d14cb6bc64b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cef07251311f8667e : PortOrder.Rule (edge c92bf3bf4e741d02f) :=
  PortOrder.labelled c92bf3bf4e741d02f (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c2579e5396c1563d7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c2579e5396c1563d7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c31a37cbb7ed886de) (by exact @c7227043c9b76d235))
    cabebcacb39c75a50 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c92bf3bf4e741d02f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c2579e5396c1563d7 c506505ea77394bb5) p)) (cabebcacb39c75a50 e.1) (cabebcacb39c75a50 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c9a64381bb726a1d6 : Rule (edge cd9805a6cfb41e1eb) :=
  labelled_rule cd9805a6cfb41e1eb c2173d6f991883e70 cb3ea87e2ae84f397 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c2fbf05f4dccaac91 : PortOrder.Middle (edge c2ed5ee2282c41486) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2ed5ee2282c41486) c787eba87ada9d520 29 11 16 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (15,14,true,0), (6,4,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2ed5ee2282c41486) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c37b7078c1a9ea238 : Universal (edge c3f012eb1a9a72545) 17 :=
  combine_pieces c3f012eb1a9a72545 c219548f665b0264b c9c56a56a83cfa501 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @c87f355a3fb1d1188) (by exact @cb140e1437fd9cd2e) (by decide) (by decide)

theorem c3ba1ab65e878d0f2 : Universal (edge cd91dde219eada20c) 18 :=
  combine_pieces cd91dde219eada20c c4dab4577a36c5fb6 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c087e81648f67e15f) (by exact @c1b081e799af32f1d) (by decide) (by decide)

theorem cb7e9c05900795aa7 : PortOrder.Middle (edge c6969f009e88314c5) 31 11 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6969f009e88314c5) c5d66dd94c552cc51 31 11 18 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (15,14,true,0), (6,4,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6969f009e88314c5) (edge c4781a4657d72e7b6) c5d66dd94c552cc51 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cae0b225e563c4b23 : Universal (edge cc19ad976470ed717) 13 :=
  combine_pieces cc19ad976470ed717 c9b864fd615b544d6 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @cf85807a9c359c955) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c07a40e904cd21057 : Rule (edge c93f6191c9591cf32) :=
  labelled_rule c93f6191c9591cf32 c7f26bb9220e70106 cd350978868b6fc07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @cd3753819a5643d71) (by decide) (by decide)

def cc2b7a8ede56cc274 : Rule (edge c93f6191c9591cf32) :=
  labelled_rule c93f6191c9591cf32 c4038fb9b25c265fd cfc9a430c853cc25d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @cd74e419eb1bca3b1) (by decide) (by decide)

theorem c06004cb9949396ec : PortOrder.Middle (edge cbb952d0bdb2124c8) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbb952d0bdb2124c8) c6b31a1b35ea4735d 33 13 19 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbb952d0bdb2124c8) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf89e9dc5568ca50b : Universal (edge c79404546239cd716) 20 :=
  combine_pieces c79404546239cd716 c34c48e5c53b21761 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c4ce36e91b7f556f8) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

theorem ce7480b3a1a65b55c : Universal (edge c55ff07dc62120d31) 14 :=
  combine_pieces c55ff07dc62120d31 c754bb933599995cc caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @c6c42a963d26568b1) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c45ce4b2c61726806 : Rule (edge c74b5ed804456a38f) :=
  labelled_rule c74b5ed804456a38f c7517c4eb6b9365ab cd350978868b6fc07 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @cd3753819a5643d71) (by decide) (by decide)

def cebe98f2ba1780983 : Rule (edge c74b5ed804456a38f) :=
  labelled_rule c74b5ed804456a38f c23c160a343dda29e cfc9a430c853cc25d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @cd74e419eb1bca3b1) (by decide) (by decide)

def c19ae02aeb29181dc : Rule (edge cfd1bcff24164a5bd) :=
  labelled_rule cfd1bcff24164a5bd c7517c4eb6b9365ab cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5]).get
    10 20 (by exact @c33502228f278a7e3) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c6827e4217fc1d5ea : PortOrder.Middle (edge c0657a0b8e3cc7966) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0657a0b8e3cc7966) c18e596bb30af1acf 35 15 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0657a0b8e3cc7966) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf95eb59f11fa1e84 : Universal (edge cebed4a9f3ba3695a) 21 :=
  combine_pieces cebed4a9f3ba3695a c96c41e37559dd2b6 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cbc9e560ed3051062) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

theorem c97c00fa072aac898 : Universal (edge cb1e78dc5e521d4e9) 15 :=
  combine_pieces cb1e78dc5e521d4e9 c31a315bceec507b8 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @cae352701552748f8) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cebaa32162cf81150 : Rule (edge c8a1b5bad1b634a13) :=
  labelled_rule c8a1b5bad1b634a13 c610b7f39ce6e06a1 cfc9a430c853cc25d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @cd74e419eb1bca3b1) (by decide) (by decide)

def c2d5cba18841b57e9 : Rule (edge cf444714d7427b2cd) :=
  labelled_rule cf444714d7427b2cd c69d8d0d152c89ee5 cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c15e008e9d80b0b41 : PortOrder.Middle (edge c4ce67210332274a4) 37 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4ce67210332274a4) cde678aa0c130794b 37 17 21 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,false,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (17,8,true,0), (15,14,true,0), (18,8,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4ce67210332274a4) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf7db7092a4edc036 : Rule (edge c6e400a64c2349b05) :=
  labelled_rule c6e400a64c2349b05 c8fc51f7eb37c7936 cfc9a430c853cc25d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @cd74e419eb1bca3b1) (by decide) (by decide)

def c86493ac68961a3eb : Rule (edge ce9c6d8355c729772) :=
  labelled_rule ce9c6d8355c729772 c014a5221047c15a2 cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c357af7bf53c4accd : PortOrder.Middle (edge c70c0a15286025d90) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c70c0a15286025d90) ca78d60f71c41ab86 39 16 19 {8}
    [(7,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,8,false,0), (17,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (18,8,false,0), (19,8,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c70c0a15286025d90) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c033f93ffe76ae10d : Rule (edge c23d7709ebc0ff6ac) :=
  labelled_rule c23d7709ebc0ff6ac c0ac2352b3caf5ecb cfc9a430c853cc25d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 12 (by exact @ca55cf2462b51fe6b) (by exact @cd74e419eb1bca3b1) (by decide) (by decide)

theorem c7ef02d89d7fdce9c : PortOrder.Middle (edge c6c50706399fda6c1) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6c50706399fda6c1) ccd06ab1493bf4351 33 13 19 {4}
    [(3,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,true,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,14,false,0), (17,8,false,0), (5,4,true,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6c50706399fda6c1) (edge c4781a4657d72e7b6) ccd06ab1493bf4351 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5ad26a494618bc83 : Universal (edge cdd62d365fc5fa786) 20 :=
  combine_pieces cdd62d365fc5fa786 c16c79a23bb67a484 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c8fd761d728921ebc) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

theorem c1ff9c9f1045de6ed : PortOrder.Middle (edge c36a0a3ba760bac47) 20 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c36a0a3ba760bac47) c05dae9f947781aa8 20 8 12 {3}
    [(2,3,false,0), (11,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,9,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (12,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c36a0a3ba760bac47) (edge c4781a4657d72e7b6) c05dae9f947781aa8 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c391434b73f294695 : PortOrder.Middle (edge c7bc2f5810a85cd04) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7bc2f5810a85cd04) cbabba3f45cb27c6c 35 14 19 {4}
    [(3,4,true,0), (5,4,true,0), (2,3,false,0), (1,2,true,0), (0,1,false,0), (7,1,false,0), (12,0,true,0), (8,7,false,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (14,13,true,0), (15,14,false,0), (18,8,false,0), (6,4,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7bc2f5810a85cd04) (edge c4781a4657d72e7b6) cbabba3f45cb27c6c {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6caa1092705c121d : Universal (edge c05e53a8cee0d9f04) 21 :=
  combine_pieces c05e53a8cee0d9f04 c1e9a23e9944f1979 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cc1895bc35dc55235) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

theorem c1e4a2bde428657ac : PortOrder.Middle (edge ca53d2db5377b9f14) 22 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca53d2db5377b9f14) c66012709d7b2c0ff 22 10 14 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (5,3,true,0), (11,3,false,0), (10,9,true,0), (6,3,true,0), (12,3,true,0), (13,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca53d2db5377b9f14) (edge c4781a4657d72e7b6) c66012709d7b2c0ff {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccdda04a7178c849d : Rule (edge c08567c98f7f04e6e) :=
  labelled_rule c08567c98f7f04e6e c506505ea77394bb5 cbf76d690bf9c714c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @c8e2e57f0445fd208) (by decide) (by decide)

def c8b85bfd1f47ffa63 : Rule (edge c7bc2f5810a85cd04) :=
  labelled_rule c7bc2f5810a85cd04 c7ee418bb889beef0 cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @cb03968306f208b9c) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem ccb25626855292216 : PortOrder.Middle (edge c54f10de3bfe272c1) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c54f10de3bfe272c1) cde678aa0c130794b 37 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (17,8,false,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c54f10de3bfe272c1) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c634961f292e29cf9 : Rule (edge c54f10de3bfe272c1) :=
  labelled_rule c54f10de3bfe272c1 c7f27ef9b1f26ba5f cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c18d6e22e7c57e36d : PortOrder.Middle (edge c3bbf7220ee15116a) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3bbf7220ee15116a) ca78d60f71c41ab86 39 16 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (18,8,false,0), (19,8,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3bbf7220ee15116a) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce3a6043234bbd7e1 : PortOrder.Middle (edge c8dc76cd033b805f6) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8dc76cd033b805f6) c18e596bb30af1acf 35 14 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (10,8,false,0), (11,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8dc76cd033b805f6) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbd2d9fc6d870a1c4 : PortOrder.Middle (edge ce607f6107a187d08) 22 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce607f6107a187d08) c66012709d7b2c0ff 22 6 11 {3}
    [(2,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,3,true,0), (12,3,true,0), (4,3,false,0), (10,9,false,0), (5,3,false,0), (6,3,false,0), (13,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce607f6107a187d08) (edge c4781a4657d72e7b6) c66012709d7b2c0ff {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9ec430a53fecee4a : Rule (edge c8dc76cd033b805f6) :=
  labelled_rule c8dc76cd033b805f6 c2be4a491bcf37cda cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem ce4598addb88148c0 : PortOrder.Middle (edge c3b86c31f4d9ef1b4) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3b86c31f4d9ef1b4) cde678aa0c130794b 37 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (10,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (11,8,false,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3b86c31f4d9ef1b4) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3ea7f3e71bcc3c39 : PortOrder.Middle (edge cb8fe448ecfa5f0e8) 23 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb8fe448ecfa5f0e8) cbe2cb749c41b44f3 23 6 11 {3}
    [(2,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,3,true,0), (12,3,true,0), (4,3,false,0), (5,3,false,0), (10,9,false,0), (6,3,false,0), (13,3,false,0), (14,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb8fe448ecfa5f0e8) (edge c4781a4657d72e7b6) cbe2cb749c41b44f3 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9049309b3b7d6d6a : Rule (edge c3b86c31f4d9ef1b4) :=
  labelled_rule c3b86c31f4d9ef1b4 c0b149af1820c471a cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem cc038ecca11efcae0 : PortOrder.Middle (edge cb870b208b03000f2) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb870b208b03000f2) c18e596bb30af1acf 35 14 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,true,0), (13,12,false,0), (4,3,false,0), (14,13,true,0), (5,4,true,0), (6,4,true,0), (15,14,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb870b208b03000f2) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2a4b897395bb7ec3 : PortOrder.Middle (edge c39ba9d154ddb6f02) 22 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c39ba9d154ddb6f02) c66012709d7b2c0ff 22 6 11 {3}
    [(2,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (11,3,true,0), (12,3,true,0), (13,3,true,0), (10,9,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c39ba9d154ddb6f02) (edge c4781a4657d72e7b6) c66012709d7b2c0ff {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc5841317edb07468 : Rule (edge cb870b208b03000f2) :=
  labelled_rule cb870b208b03000f2 cdc02e8a138f99634 cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem s66cap (r t : ℕ) : s66cost r t≤1 := by
  have core : s66coreCost t≤0 := by unfold s66coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s66coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s66cost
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

def c46a289b6b246bd8c : Rule (edge c2737c131aef2ca3e) :=
  labelled_rule c2737c131aef2ca3e c506505ea77394bb5 c5f6f2b584a07bafa ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c97ac54a402d41e5f) (by decide) (by decide)

theorem cd11e4c592f771d45 : Universal (edge c320208c0cf08b23e) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c320208c0cf08b23e) 24 _ R ht size
  intro U _ R ht size
  exact cebefd92d04651337.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c7c160b45e3c4659a : Universal (edge cd6a555abd321da91) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cd6a555abd321da91) 26 _ R ht size
  intro U _ R ht size
  exact c6d7b77a09191fbb0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def c0f8f23bd831a3464 : PortOrder.Rule (edge cbf708d3be68e10f9) :=
  PortOrder.labelled cbf708d3be68e10f9 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cfc11065b2fe7718f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cfc11065b2fe7718f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @cab9b366d634c4495) (by exact @c7227043c9b76d235))
    cabebcacb39c75a50 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbf708d3be68e10f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cfc11065b2fe7718f c506505ea77394bb5) p)) (cabebcacb39c75a50 e.1) (cabebcacb39c75a50 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c24a1d48cabfd8541 : Universal (edge c22739b4008912081) 14 :=
  combine_pieces c22739b4008912081 c21d6b4b6e2e72874 c34ba30f442938e5f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c96a43e456a0e89a4) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

theorem cc7049c04182ed851 : Universal (edge c28eb56830310a847) 15 :=
  combine_pieces c28eb56830310a847 c66fe8c4eedcf99b7 c34ba30f442938e5f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @c05e2d8f6662d9e7a) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

theorem cccba8f63625ba521 : Universal (edge ce9cde203b906fb2f) 16 :=
  combine_pieces ce9cde203b906fb2f c7fad7dbefe3c57fe c34ba30f442938e5f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @c4e779bf0a02d3a83) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

theorem c52c66e74f332db1d : Universal (edge c3dcd9d52863ecee5) 17 :=
  combine_pieces c3dcd9d52863ecee5 c2173d6f991883e70 c34ba30f442938e5f ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c7296313d02fa6288) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

def cfd9de5de6e8c685f : Rule (edge c64498b3345987135) :=
  labelled_rule c64498b3345987135 c506505ea77394bb5 ca76a4cfa60727b97 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc8eaa9b50efa26e9) (by decide) (by decide)

theorem c1914afae2c48f806 : PortOrder.Middle (edge cc5f849d611dfc464) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc5f849d611dfc464) c787eba87ada9d520 29 12 16 {8}
    [(7,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc5f849d611dfc464) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd7542fe39f502dfe : Universal (edge c5016d9d1c24c3881) 11 :=
  combine_pieces c5016d9d1c24c3881 ce626dbab01b6386f ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @cfc391206943aea8b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c4c32abcc74cb8fac : Rule (edge c66783f5f4c42eef8) :=
  labelled_rule c66783f5f4c42eef8 ca7041f2c8a3cbc40 cbcdbc32905eeba56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @c7ef576e8d13563da) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem cbbd821584f7ba71b : Universal (edge cc5c4f3b75a40fd5b) 17 :=
  combine_pieces cc5c4f3b75a40fd5b c219548f665b0264b c42c1db516ec4aca8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @c87f355a3fb1d1188) (by exact @c315adaebfe8bd689) (by decide) (by decide)

theorem c5c21815c57c45466 : PortOrder.Middle (edge c51c0d39488460839) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c51c0d39488460839) cfaf2d9bf7de09a36 31 13 18 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c51c0d39488460839) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c71130bba3be57545 : Rule (edge c4af5bd268309c073) :=
  labelled_rule c4af5bd268309c073 ca7041f2c8a3cbc40 c9b864fd615b544d6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c7ef576e8d13563da) (by exact @cf85807a9c359c955) (by decide) (by decide)

def cb32717ceeef83612 : Rule (edge c4af5bd268309c073) :=
  labelled_rule c4af5bd268309c073 c7f26bb9220e70106 c48d7ff0a65588e9a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 9 (by exact @ccc703347109a2ab0) (by exact @c1f3af9dd038bea6e) (by decide) (by decide)

theorem c093f6e0cec648439 : PortOrder.Middle (edge c1443373dac6a67ae) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1443373dac6a67ae) c6b31a1b35ea4735d 33 13 19 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1443373dac6a67ae) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9bea4f138d10603f : Universal (edge cc3f40175ebd29f0a) 20 :=
  combine_pieces cc3f40175ebd29f0a c34c48e5c53b21761 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c4ce36e91b7f556f8) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

def cf2d0a0d93bbf7c47 : Rule (edge cd47554fa18260fdc) :=
  labelled_rule cd47554fa18260fdc c23c160a343dda29e c8be1d2b965ac5d02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @cb5a683a040a31d0c) (by decide) (by decide)

def cd3930aeeae29c53e : Rule (edge cd47554fa18260fdc) :=
  labelled_rule cd47554fa18260fdc c7517c4eb6b9365ab c48d7ff0a65588e9a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 9 (by exact @c33502228f278a7e3) (by exact @c1f3af9dd038bea6e) (by decide) (by decide)

theorem c2802e614f434cd79 : PortOrder.Middle (edge cef441623f5ea7a6d) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cef441623f5ea7a6d) c18e596bb30af1acf 35 15 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cef441623f5ea7a6d) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3c3c5c77d90f10a2 : Universal (edge c061bd7e32224b540) 21 :=
  combine_pieces c061bd7e32224b540 c96c41e37559dd2b6 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cbc9e560ed3051062) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

def c075a5b03f01d5102 : Rule (edge cd3947a38af4d321a) :=
  labelled_rule cd3947a38af4d321a c610b7f39ce6e06a1 c8be1d2b965ac5d02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @cb5a683a040a31d0c) (by decide) (by decide)

theorem c2b1fc43e3a768ffa : PortOrder.Middle (edge c6c53025eee26ba11) 37 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6c53025eee26ba11) cde678aa0c130794b 37 17 21 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0), (17,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (18,8,true,0), (19,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6c53025eee26ba11) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c408af07ec97c4e12 : Rule (edge c21b6e05bc4734963) :=
  labelled_rule c21b6e05bc4734963 c8fc51f7eb37c7936 c8be1d2b965ac5d02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @cb5a683a040a31d0c) (by decide) (by decide)

theorem c8487dce79302734d : PortOrder.Middle (edge c332876c96446f223) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c332876c96446f223) ca78d60f71c41ab86 39 16 19 {8}
    [(7,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,8,false,0), (17,8,false,0), (18,8,false,0), (19,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c332876c96446f223) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c4e9524572abb45fe : Rule (edge c9382cab5fb4d5704) :=
  labelled_rule c9382cab5fb4d5704 c0ac2352b3caf5ecb c8be1d2b965ac5d02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 11 (by exact @ca55cf2462b51fe6b) (by exact @cb5a683a040a31d0c) (by decide) (by decide)

theorem c597dad4f45cf7268 : PortOrder.Middle (edge c597781f6656d26d7) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c597781f6656d26d7) cfaf2d9bf7de09a36 31 13 18 {8}
    [(7,8,false,0), (16,8,false,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c597781f6656d26d7) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccc97d46ced0fb3d2 : Rule (edge c850b2369eddfa775) :=
  labelled_rule c850b2369eddfa775 ca7041f2c8a3cbc40 c42e61edf586c36ee ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 9 (by exact @c7ef576e8d13563da) (by exact @c11ab24de65d1e436) (by decide) (by decide)

theorem c8e5ed1a80fb522eb : PortOrder.Middle (edge c446bb0c99fe8641b) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c446bb0c99fe8641b) c6b31a1b35ea4735d 33 13 19 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (17,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c446bb0c99fe8641b) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c0edc0d17449a1f56 : Rule (edge ca7c163a4ac13beea) :=
  labelled_rule ca7c163a4ac13beea ca7041f2c8a3cbc40 c310b72a808fa5a12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    6 11 (by exact @c7ef576e8d13563da) (by exact @c80bea6bbc2f52a85) (by decide) (by decide)

def c7df77c1babdfcd2f : Rule (edge ca7c163a4ac13beea) :=
  labelled_rule ca7c163a4ac13beea ca282e1e1c9e3dbd2 c48d7ff0a65588e9a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 9 (by exact @cc5ecbedd8b054a9b) (by exact @c1f3af9dd038bea6e) (by decide) (by decide)

theorem c15b18650e1807328 : Universal (edge c5ed3e0b4cdac3674) 20 :=
  combine_pieces c5ed3e0b4cdac3674 c16c79a23bb67a484 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 13 (by exact @c8fd761d728921ebc) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

theorem ca4d68b96f43db61f : PortOrder.Middle (edge c6987284cb714fe42) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6987284cb714fe42) c18e596bb30af1acf 35 15 20 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,false,0), (14,13,false,0), (5,4,true,0), (6,4,true,0), (15,14,true,0), (17,8,true,0), (18,8,true,0), (16,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6987284cb714fe42) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6622efca99a33a84 : Universal (edge c805aca1094d9fe75) 21 :=
  combine_pieces c805aca1094d9fe75 c1e9a23e9944f1979 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cc1895bc35dc55235) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

theorem cc5e0bc6dbb533cc0 : Universal (edge ce938112f6389feef) 11 :=
  combine_pieces ce938112f6389feef c8be1d2b965ac5d02 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    11 1 (by exact @cb5a683a040a31d0c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4af86f18e2f6c634 : PortOrder.Middle (edge cf5e872a498fe2c5d) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf5e872a498fe2c5d) cde678aa0c130794b 37 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf5e872a498fe2c5d) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c103ed71f473ad55c : PortOrder.Middle (edge c4ce75da3f0864a8c) 39 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4ce75da3f0864a8c) ca78d60f71c41ab86 39 16 19 {8}
    [(7,8,true,0), (16,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,8,false,0), (18,8,false,0), (19,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (20,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4ce75da3f0864a8c) (edge c4781a4657d72e7b6) ca78d60f71c41ab86 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c17a4889bdc6c352c : PortOrder.Middle (edge c5dc342aac36b3a9b) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5dc342aac36b3a9b) c18e596bb30af1acf 35 14 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (10,8,false,0), (11,8,false,0), (18,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5dc342aac36b3a9b) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbdd84380ca1530e4 : PortOrder.Middle (edge c0eab5f88fc932349) 21 5 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0eab5f88fc932349) c64d7409049384c3a 21 5 10 {7}
    [(6,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,false,0), (3,2,true,0), (11,7,true,0), (12,7,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (9,7,false,0), (10,7,false,0), (13,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0eab5f88fc932349) (edge c4781a4657d72e7b6) c64d7409049384c3a {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbb623a4e99a424d7 : Universal (edge cad25b1918ac5e1c0) 11 :=
  combine_pieces cad25b1918ac5e1c0 c8be1d2b965ac5d02 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @cb5a683a040a31d0c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c04e00551164ce0bf : PortOrder.Middle (edge c8ee3f1bb375504e4) 37 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8ee3f1bb375504e4) cde678aa0c130794b 37 15 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (18,8,false,0), (19,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8ee3f1bb375504e4) (edge c4781a4657d72e7b6) cde678aa0c130794b {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c717f7c6f0777e5c0 : PortOrder.Middle (edge ca26888db24acff55) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca26888db24acff55) c18e596bb30af1acf 35 14 19 {8}
    [(7,8,true,0), (16,8,true,0), (17,8,true,0), (18,8,true,0), (1,7,true,0), (0,1,false,0), (2,1,false,0), (12,0,true,0), (3,2,false,0), (13,12,false,0), (4,3,true,0), (14,13,true,0), (5,4,false,0), (6,4,false,0), (15,14,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca26888db24acff55) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5dcf3785ea15f34a : PortOrder.Middle (edge ce5221e430569be44) 21 5 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce5221e430569be44) c64d7409049384c3a 21 5 10 {7}
    [(6,7,true,0), (0,6,true,0), (1,0,false,0), (2,1,false,0), (3,2,true,0), (11,7,true,0), (12,7,true,0), (13,7,true,0), (4,3,false,0), (5,3,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce5221e430569be44) (edge c4781a4657d72e7b6) c64d7409049384c3a {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfaa7f8cbd8c02e3c : Universal (edge cc9885e8f32c658f7) 11 :=
  combine_pieces cc9885e8f32c658f7 c8be1d2b965ac5d02 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 3 (by exact @cb5a683a040a31d0c) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s67cap (r t : ℕ) : s67cost r t≤1 := by
  have core : s67coreCost t≤0 := by unfold s67coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s67coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s67cost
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

def c1a367e1c6246b03b : Rule (edge c16a21055753ceb88) :=
  labelled_rule c16a21055753ceb88 c506505ea77394bb5 c90e99525d9c31673 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cc0215b7d77282d7a) (by decide) (by decide)

def c2f09c4989ae8fb6d : Rule (edge ccdce5709991bdf62) :=
  labelled_rule ccdce5709991bdf62 c9c516601f3a3b60e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @cf7b807b42b010f4f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c366471992560574f : Rule (edge ccdce5709991bdf62) :=
  labelled_rule ccdce5709991bdf62 c6908af8c87dfe9b6 ce7bd925f4973ffca ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3)]).get
    4 4 (by exact @cad6b16d14ebaaee9) (by exact @c7f8593e858921f92) (by decide) (by decide)

def c0241413d2eb6b7ac : Rule (edge ccdce5709991bdf62) :=
  labelled_rule ccdce5709991bdf62 caa9b670edd814cb1 c27396d2ad60d9246 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2)]).get
    6 3 (by exact @c834a1ebfbea65086) (by exact @cda1f5a98141149ef) (by decide) (by decide)

theorem c9d05902a27b9d54a : Universal (edge cc039215554f3da1e) 8 :=
  combine_pieces cc039215554f3da1e caaec4a267b523002 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    6 2 (by exact @c8aa9d66f68265eb7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cfa0cfbd8aa183ea4 : Rule (edge c67dc992681901b70) :=
  labelled_rule c67dc992681901b70 c6908af8c87dfe9b6 c61c0e340bc2fa168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @cad6b16d14ebaaee9) (by exact @c702a2437bd6fe094) (by decide) (by decide)

def cdb9f454e5394d8f1 : Rule (edge ce1cb98a41093659a) :=
  labelled_rule ce1cb98a41093659a caa9b670edd814cb1 cca39c7de4ad11676 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    6 7 (by exact @c834a1ebfbea65086) (by exact @c841a34b35e76a201) (by decide) (by decide)

def ca093896167d48850 : Rule (edge ce1cb98a41093659a) :=
  labelled_rule ce1cb98a41093659a c6908af8c87dfe9b6 ccd5fc972f10e9e6f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    4 8 (by exact @cad6b16d14ebaaee9) (by exact @c6d00bc8e9f395056) (by decide) (by decide)

theorem c71f120b9bf2ebcb6 : Universal (edge c17c38d94fe9eee6b) 12 :=
  combine_pieces c17c38d94fe9eee6b ce9a9fe1773e586bb cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @ce3ccd51c0f0b29af) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem cc9e0363bf764da37 : Universal (edge cd77e39fa717bffe3) 13 :=
  combine_pieces cd77e39fa717bffe3 c21d6b4b6e2e72874 cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @c96a43e456a0e89a4) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem ca1e1d1ef9d57f825 : Universal (edge c6966b44c42a0f869) 14 :=
  combine_pieces c6966b44c42a0f869 c66fe8c4eedcf99b7 cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 7 (by exact @c05e2d8f6662d9e7a) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem c80ce68d8ad1102f9 : Universal (edge ce275ac311416c41c) 15 :=
  combine_pieces ce275ac311416c41c c7fad7dbefe3c57fe cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 7 (by exact @c4e779bf0a02d3a83) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem ca403124ed670a226 : Universal (edge cdcd966929b1d156f) 16 :=
  combine_pieces cdcd966929b1d156f c2173d6f991883e70 cfbb457d060ee95f4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 7 (by exact @c7296313d02fa6288) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def ce5c6e4c8932b70cb : Rule (edge caded569391a9f18f) :=
  labelled_rule caded569391a9f18f c506505ea77394bb5 c2fc372dfef73d205 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cdf55df7c36a7df85) (by decide) (by decide)

theorem c039d6830b8e50bbd : PortOrder.Middle (edge ca7e90c0122d92d26) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca7e90c0122d92d26) c787eba87ada9d520 29 13 16 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca7e90c0122d92d26) (edge c4781a4657d72e7b6) c787eba87ada9d520 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7d186ea6d0f09d0b : Rule (edge cba9285e57a37f963) :=
  labelled_rule cba9285e57a37f963 caa9b670edd814cb1 cbcdbc32905eeba56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    6 8 (by exact @c834a1ebfbea65086) (by exact @c9ead967d090b4657) (by decide) (by decide)

theorem c11d2cffe2bf4a2e5 : Universal (edge c575ec6dce026652c) 12 :=
  combine_pieces c575ec6dce026652c cfbb457d060ee95f4 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @c6d0ac189fb348430) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c8cee720244836171 : PortOrder.Middle (edge c3b58cf9560647245) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3b58cf9560647245) cfaf2d9bf7de09a36 31 13 17 {8}
    [(7,8,false,0), (9,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (6,4,false,0), (15,14,true,0), (10,8,true,0), (11,8,true,0), (16,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3b58cf9560647245) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cee3a42bc17e76041 : Rule (edge c2915f34f12035e6a) :=
  labelled_rule c2915f34f12035e6a caa9b670edd814cb1 c9b864fd615b544d6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    6 10 (by exact @c834a1ebfbea65086) (by exact @cf85807a9c359c955) (by decide) (by decide)

def c30b24a16fdfb2b31 : Rule (edge c2915f34f12035e6a) :=
  labelled_rule c2915f34f12035e6a c7f26bb9220e70106 c582ae9482c476242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @ce3940088ab814865) (by decide) (by decide)

theorem c4712896f47c2a2a9 : Universal (edge cdba7397a7d24a148) 13 :=
  combine_pieces cdba7397a7d24a148 c27f045482b4c24b2 cfbb457d060ee95f4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @c76806c73759d4979) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem ca03121dea10dbf0b : PortOrder.Middle (edge cd37633e142ac7426) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd37633e142ac7426) c6b31a1b35ea4735d 33 13 18 {8}
    [(7,8,false,0), (9,8,true,0), (10,8,true,0), (1,7,false,0), (0,1,true,0), (2,1,true,0), (12,0,false,0), (3,2,true,0), (13,12,true,0), (4,3,true,0), (14,13,false,0), (5,4,false,0), (15,14,true,0), (6,4,false,0), (11,8,true,0), (16,8,true,0), (17,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd37633e142ac7426) (edge c4781a4657d72e7b6) c6b31a1b35ea4735d {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9079b820e058d0fc : Universal (edge c5381c1ef23dcc5e3) 19 :=
  combine_pieces c5381c1ef23dcc5e3 c34c48e5c53b21761 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6]).get
    11 12 (by exact @c4ce36e91b7f556f8) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

def c2d88b679b8c12847 : Rule (edge c28d72bd76f952366) :=
  labelled_rule c28d72bd76f952366 c23c160a343dda29e cfa0d9411e073e396 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c9de52e7865b88c98) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

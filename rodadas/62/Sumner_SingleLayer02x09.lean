import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cb96737e11a99be29 : PortOrder.Middle (edge c687b7b6f004aff85) 37 16 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c687b7b6f004aff85) c84dce671f166a200 37 16 20 {7}
    [(1,7,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (17,7,true,0), (18,7,true,0), (0,1,true,0), (2,1,true,0), (11,0,false,0), (3,2,false,0), (12,11,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (19,7,true,0), (16,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c687b7b6f004aff85) (edge c4781a4657d72e7b6) c84dce671f166a200 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf177187d7d3b4769 : Rule (edge c6267d2f7d4c90155) :=
  labelled_rule c6267d2f7d4c90155 c610b7f39ce6e06a1 cf0e5a0877432669e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c961a1b9b6790a2f7) (by decide) (by decide)

theorem c7aff3a017a32241c : PortOrder.Middle (edge ca7164b7eb6d84c41) 18 5 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca7164b7eb6d84c41) c1705d379affa8eda 18 5 9 {6}
    [(0,6,true,0), (10,6,true,0), (11,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca7164b7eb6d84c41) (edge c4781a4657d72e7b6) c1705d379affa8eda {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s100cap (r t : ℕ) : s100cost r t≤0 := by
  have core : s100coreCost t≤0 := by unfold s100coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s100coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s100cost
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

theorem cb1bb57c2ddc7e46c : PortOrder.Middle (edge c91fe80eec490456d) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c91fe80eec490456d) c2678ce52dc37ba68 20 7 10 {7}
    [(1,7,false,0), (0,1,true,0), (2,1,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (8,7,true,0), (11,0,false,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c91fe80eec490456d) (edge c4781a4657d72e7b6) c2678ce52dc37ba68 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6a032737e2d83e6e : Universal (edge c97f5cbd1ab1a798b) 13 :=
  combine_pieces c97f5cbd1ab1a798b cacadf4376a871832 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @cfaa11b25c83774c6) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c4e787faccf20d514 : Universal (edge c6614460aec0e55fa) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c6614460aec0e55fa) 24 _ R ht size
  intro U _ R ht size
  exact c6a33652dae7b8c8f.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c7245c944757a9dfc : Universal (edge c0a80169343902394) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c0a80169343902394) 26 _ R ht size
  intro U _ R ht size
  exact cf8abc97330803274.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c3f38686c70ba8ba2 : PortOrder.Middle (edge c6b9ec7740ba60f85) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6b9ec7740ba60f85) c18ae735e395f6614 28 12 15 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (10,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,8,false,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6b9ec7740ba60f85) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c12719aff2c44b713 : Universal (edge c185cf68ced30d93e) 16 :=
  combine_pieces c185cf68ced30d93e cc4904fb143b6ff8f cd26479f091f151f0 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @cd91ffb8e84a7e3c8) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem cb8453a5bf21caf2c : PortOrder.Middle (edge c63e595a10360995f) 32 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c63e595a10360995f) c35af190439e57325 32 14 19 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (10,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,8,false,0), (14,0,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c63e595a10360995f) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c22387da17f6cfda3 : Universal (edge c4af241099c47d8c1) 18 :=
  combine_pieces c4af241099c47d8c1 c1e05461cb8b3aad5 cd26479f091f151f0 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @cd2492452e96fd7c5) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem c674c7d1c3b6d5b75 : PortOrder.Middle (edge c616c4a6685d55cca) 34 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c616c4a6685d55cca) c2ac5dcf935317cd9 34 15 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (10,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,8,false,0), (16,0,true,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c616c4a6685d55cca) (edge c4781a4657d72e7b6) c2ac5dcf935317cd9 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf59d2ae9ebaca06e : PortOrder.Middle (edge c78488a329b20a5cb) 36 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c78488a329b20a5cb) cab8b0231d563b825 36 16 19 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,false,0), (10,8,false,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (11,8,false,0), (18,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c78488a329b20a5cb) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c704c4a3a7af5ca37 : Universal (edge c6a73e9eb72af115e) 20 :=
  combine_pieces c6a73e9eb72af115e cace278a55e72c207 cd26479f091f151f0 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 11 (by exact @c05e321928f23d297) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem cdd1c816336429beb : PortOrder.Middle (edge c1345238e9a12f6d7) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1345238e9a12f6d7) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1345238e9a12f6d7) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0f15da7543eba733 : PortOrder.Middle (edge ccd64883e06e4cd9d) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccd64883e06e4cd9d) cf6b3de6690796862 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccd64883e06e4cd9d) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c08a3799a22b68b8b : PortOrder.Middle (edge c94c5c03693afae67) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c94c5c03693afae67) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c94c5c03693afae67) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0fa5f0715fa9a2bd : PortOrder.Middle (edge ce399941928054f9d) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce399941928054f9d) cdf0a28acf3bf3a76 37 17 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce399941928054f9d) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8ed8104be0e3df9d : PortOrder.Middle (edge c533a231a5c9d6f21) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c533a231a5c9d6f21) c867746e526138f54 31 13 17 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (15,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c533a231a5c9d6f21) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c345c4b9179e7289c : PortOrder.Middle (edge cb6688d6f54b4858d) 18 8 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb6688d6f54b4858d) c43ca21eb6b2d4785 18 8 12 {7}
    [(6,7,false,0), (8,7,true,0), (11,7,false,0), (0,6,true,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,7,true,0), (10,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb6688d6f54b4858d) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb07aae33d30e49e8 : Rule (edge c06e622665a2f0be5) :=
  labelled_rule c06e622665a2f0be5 c506505ea77394bb5 c4bf4c48ec4d993d8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c85eb94d402e37782) (by decide) (by decide)

theorem ccb546e992f01a5c5 : Universal (edge c3509feff1e5cf611) 13 :=
  combine_pieces c3509feff1e5cf611 c02cc14c5c84a82ab c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @cc5ba001de1ffd8c8) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem cffe9baa5bcd9fa40 : PortOrder.Middle (edge c464befcaa648b593) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c464befcaa648b593) cf6b3de6690796862 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (15,12,true,0), (17,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c464befcaa648b593) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c21271efc4f4880a2 : PortOrder.Middle (edge c96736e8a26192d20) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c96736e8a26192d20) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (18,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c96736e8a26192d20) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c45f4590efa94bb53 : PortOrder.Middle (edge cdc7f466391954eb2) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdc7f466391954eb2) cf6b3de6690796862 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,true,0), (9,7,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,true,0), (15,12,true,0), (16,12,false,0), (17,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdc7f466391954eb2) (edge c4781a4657d72e7b6) cf6b3de6690796862 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s101cap (r t : ℕ) : s101cost r t≤0 := by
  have core : s101coreCost t≤0 := by unfold s101coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s101coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s101cost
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

noncomputable def c6e785160fc0e7982 : PortOrder.Rule (edge c37de5e9635024c67) :=
  PortOrder.labelled c37de5e9635024c67 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 15 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce412a31304370f66 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ce412a31304370f66 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c1836d1de866b6c22) (by exact @c7227043c9b76d235))
    cd8e8c16ee9f46191 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c37de5e9635024c67.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ce412a31304370f66 c506505ea77394bb5) p)) (cd8e8c16ee9f46191 e.1) (cd8e8c16ee9f46191 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c38ee8f03e3a763dd : PortOrder.Middle (edge c8fca3a800dbf7f26) 40 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8fca3a800dbf7f26) c7115ccefc9c1e088 40 18 21 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (1,12,false,0), (2,1,true,0), (3,2,false,0), (8,2,false,0), (4,3,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (19,0,true,0), (20,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8fca3a800dbf7f26) (edge c4781a4657d72e7b6) c7115ccefc9c1e088 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def cad456e2ce9185709 : PortOrder.Rule (edge c252253c11f895f3a) :=
  PortOrder.labelled c252253c11f895f3a (PortOrder.four 0 3 6 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 9 8 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5eafef575eb37fe3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5eafef575eb37fe3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5dd9063322d1e8f8) (by exact @c7227043c9b76d235))
    cce0b28226f779ba2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c252253c11f895f3a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5eafef575eb37fe3 c506505ea77394bb5) p)) (cce0b28226f779ba2 e.1) (cce0b28226f779ba2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8171b8ea81c0dfa9 : PortOrder.Middle (edge c02053c488708e79f) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c02053c488708e79f) c8d4aa22e0a24a807 29 11 16 {12}
    [(11,12,false,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c02053c488708e79f) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

noncomputable def c4796f180cb645147 : PortOrder.Rule (edge cd7f8bf509a7fee42) :=
  PortOrder.labelled cd7f8bf509a7fee42 (PortOrder.four 0 5 3 0) (PortOrder.four 0 8 3 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests c506505ea77394bb5 ce7947ca6cbb01957 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ce7947ca6cbb01957 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c6e65cb480d534c6c) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c120302cfe50c99e3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd7f8bf509a7fee42.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ce7947ca6cbb01957 c333a878e83ea8d96 c506505ea77394bb5) p)) (c120302cfe50c99e3 e.1) (c120302cfe50c99e3 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c519ddc295f3a4d8b : PortOrder.Middle (edge c9e40aba7027c6835) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9e40aba7027c6835) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9e40aba7027c6835) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4768746f44c461ef : PortOrder.Middle (edge c4124c24d15dbdd22) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4124c24d15dbdd22) c4ebe8a20e51268a3 33 12 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,7,false,0), (10,7,false,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4124c24d15dbdd22) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c655757d00286aecb : Universal (edge cd8785a804d0dabe5) 14 :=
  LeafCertificates.relabel cd8785a804d0dabe5 ca4aa61a30b4f6492 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c8cd20e32bd290da7) (by decide)

theorem c741c89f2d81b1372 : PortOrder.Middle (edge c4debc62267e4effe) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4debc62267e4effe) cdf0a28acf3bf3a76 37 15 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (17,12,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4debc62267e4effe) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c812bcd7a7361b546 : PortOrder.Middle (edge cd5e29b7ddd1e3e7e) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd5e29b7ddd1e3e7e) cc675074238b14520 39 17 21 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (18,12,true,0), (19,12,true,0), (20,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd5e29b7ddd1e3e7e) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb265b4d6e04348dd : PortOrder.Middle (edge cebc90d317a5d7fab) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge cebc90d317a5d7fab) c403f6eac9339131a 41 19 22 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (18,12,true,0), (19,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (20,12,true,0), (21,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cebc90d317a5d7fab) (edge c4781a4657d72e7b6) c403f6eac9339131a {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c59533ae9d4b0f861 : PortOrder.Middle (edge caad6edc805972b47) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge caad6edc805972b47) c867746e526138f54 31 12 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (14,12,true,0), (15,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caad6edc805972b47) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0f346d185a2f2403 : PortOrder.Middle (edge ce5573e9b1f6f94d0) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce5573e9b1f6f94d0) c4ebe8a20e51268a3 33 12 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,7,false,0), (10,7,false,0), (15,12,true,0), (17,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce5573e9b1f6f94d0) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce63c7b3fc3b6537e : Universal (edge c3c864695f00bc0ca) 14 :=
  LeafCertificates.relabel c3c864695f00bc0ca c7588fad7f178b726 ([0, 1, 2, 3, 4, 5, 6, 7, 8]).get true (by decide) (by decide) (by exact @c746a46b056f6bb43) (by decide)

theorem c942da2427f8521ab : PortOrder.Middle (edge c58918beb7ac1e88e) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c58918beb7ac1e88e) cdf0a28acf3bf3a76 37 15 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (17,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (18,12,true,0), (19,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c58918beb7ac1e88e) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5fdd98f651ccac0f : PortOrder.Middle (edge c4d1eb038876dc3bb) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4d1eb038876dc3bb) cc675074238b14520 39 17 21 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (17,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (19,12,true,0), (20,12,true,0), (16,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4d1eb038876dc3bb) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd7cbf3d0f0995464 : PortOrder.Middle (edge c922ed9acd3a37a6a) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c922ed9acd3a37a6a) c4ebe8a20e51268a3 33 12 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (9,7,false,0), (10,7,false,0), (15,12,true,0), (16,12,false,0), (17,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c922ed9acd3a37a6a) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1aa573194c3b20fe : Universal (edge caeb0457f06279445) 17 :=
  combine_pieces caeb0457f06279445 cc8247951e4d45caa ce7947ca6cbb01957 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c74ec41f4a4b003e9) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem cbefcb2f68b8e1c13 : PortOrder.Middle (edge cff0d1f35b74e27db) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cff0d1f35b74e27db) cdf0a28acf3bf3a76 37 15 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (18,12,true,0), (0,11,true,0), (1,0,false,0), (2,1,true,0), (7,1,true,0), (3,2,false,0), (8,7,false,0), (9,7,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (10,7,false,0), (19,12,true,0), (16,12,false,0), (17,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cff0d1f35b74e27db) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s102cap (r t : ℕ) : s102cost r t≤1 := by
  have core : s102coreCost t≤0 := by unfold s102coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s102coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s102cost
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

theorem c5117609f2e070434 : Universal (edge cf45443fe03eecaba) 24 := by
  intro V _ R ht size
  exact ce551e2b57c11c1bd.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c8f2071b77791f787 : Universal (edge cabb4644066951b19) 26 := by
  intro V _ R ht size
  exact c87aa2034fe7d3e39.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c33cea38fb5d65c62 : Universal (edge cfedf74541141dc0c) 28 := by
  intro V _ R ht size
  exact cd2ac2e108c46aee6.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c25fa19941667461f : Universal (edge c476e847888e5c1cd) 30 := by
  intro V _ R ht size
  exact c1ff616580a499bb1.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb18102e5c5f335bc : Universal (edge cdce26aa2de7acdc0) 32 := by
  intro V _ R ht size
  exact cf9ab6c959a3c3058.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ce6ed1398cc5a4de2 : Universal (edge c54186c6a82a91327) 34 := by
  intro V _ R ht size
  exact cb39ec8451a082894.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c1ab5f01335bf30dd : Universal (edge c02ad1052d6ddb8f2) 36 := by
  intro V _ R ht size
  exact cc2515e5562dd95ec.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ce418031c4da1ebc0 : Universal (edge cf76d18bc537257ff) 38 := by
  intro V _ R ht size
  exact c29ae540e87601fc0.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c01f2023e879df245 : Universal (edge c65075708f734b5b4) 40 := by
  intro V _ R ht size
  exact ced5e4c48d6e67103.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cc74d106d77179957 : Universal (edge c981513f4f4be01aa) 42 := by
  intro V _ R ht size
  exact c4a9abfdbbc4e1a56.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c3562c36e4b4f7ce9 : PortOrder.Middle (edge c4f158a2218526207) 29 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4f158a2218526207) c089e079d809f460f 29 12 17 {2}
    [(1,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (3,2,true,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4f158a2218526207) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb9df8149e72884e7 : Universal (edge cc635b0cd7116f252) 17 :=
  combine_pieces cc635b0cd7116f252 cae44a7f27cdab4cf cac25d19084c7a1f3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @ca6fc69eb2a5240a9) (by exact @c71a3618f4a27a9d5) (by decide) (by decide)

theorem cd47810c36b74dafa : PortOrder.Middle (edge ccbc70f940fcd3aea) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccbc70f940fcd3aea) cf8893fdf69daad6d 18 8 10 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (4,2,true,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccbc70f940fcd3aea) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf936dc8562dbc133 : Universal (edge c25afd5e972a2ca12) 10 :=
  combine_pieces c25afd5e972a2ca12 cf5632e1bb56aa90b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1]).get
    10 2 (by exact @c9f4fcc92d1426a6a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c97e2ee9b18ae86bd : Universal (edge cb1b26d639da9a26c) 11 :=
  combine_pieces cb1b26d639da9a26c c301488107154d758 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 4 (by exact @cb3f12bccd8d8bfc8) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c82d1dcdc482784c1 : PortOrder.Middle (edge c72a7c788dec16406) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c72a7c788dec16406) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (5,2,true,0), (6,1,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c72a7c788dec16406) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cef5de32b219bca36 : Universal (edge ce14f99a2be0109c9) 18 :=
  combine_pieces ce14f99a2be0109c9 cd00ea474f73d8fc9 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @ce788717c6c30f859) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

noncomputable def cd1a35fdae0732f08 : PortOrder.Rule (edge c9285e3d6ea34c4c5) :=
  PortOrder.labelled c9285e3d6ea34c4c5 (PortOrder.four 0 5 3 0) (PortOrder.four 0 8 3 0) (PortOrder.four 0 8 8 0)
    (PortOrder.forests c506505ea77394bb5 c34ba30f442938e5f c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34ba30f442938e5f c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c01bcb706a58a93a0) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    ca024a9bd1b4124ed (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9285e3d6ea34c4c5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34ba30f442938e5f c333a878e83ea8d96 c506505ea77394bb5) p)) (ca024a9bd1b4124ed e.1) (ca024a9bd1b4124ed e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c99b9f8c073ace8ca : PortOrder.Middle (edge c99c05e9b956d61de) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c99c05e9b956d61de) c829039d73d15c036 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (5,2,true,0), (6,1,false,0), (11,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c99c05e9b956d61de) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfe306c1dfc4bde1a : Universal (edge cb328a6587e05a79d) 12 :=
  combine_pieces cb328a6587e05a79d c62965b8e2c7d74d7 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7]).get
    11 4 (by exact @c8603679d4dc3a059) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c23fa3c941113dad6 : Rule (edge c044852ccd1fb52ab) :=
  labelled_rule c044852ccd1fb52ab c147beb9bb9d8fad7 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inr (.inl 3)]).get
    4 4 (by exact @c2e762c9b13208d3d) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c482e81e7571696be : Rule (edge c044852ccd1fb52ab) :=
  labelled_rule c044852ccd1fb52ab c4781a4657d72e7b6 cfa124b6ca429b179 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6)]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @cffb4e382d23e24c4) (by decide) (by decide)

theorem c545c89c4f13cb9cb : PortOrder.Middle (edge c4b0370644c9297ca) 11 5 5 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4b0370644c9297ca) c93c388ab868a4635 11 5 5 {4}
    [(3,4,false,0), (5,4,false,0), (6,4,false,0), (0,3,true,0), (1,0,false,0), (2,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4b0370644c9297ca) (edge c4781a4657d72e7b6) c93c388ab868a4635 {4} ([0, 0, 0, 0, 0, 0, 0]).get
    1 5 5 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c993207b671ddcf6a : Rule (edge c4b0370644c9297ca) :=
  labelled_rule c4b0370644c9297ca c17f32bc926614d44 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @c0a26b75b6c6a53a9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2a3ba2484eb24099 : Rule (edge c4b0370644c9297ca) :=
  labelled_rule c4b0370644c9297ca c506505ea77394bb5 cc9b342c6a5994905 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    0 6 (by exact @c7227043c9b76d235) (by exact @ce1e57452953bc6db) (by decide) (by decide)

theorem c3a8d4b52ce7c866a : PortOrder.Middle (edge cf78f6467ac8da5c1) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf78f6467ac8da5c1) ce1818aa41ecf3b9a 33 14 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (5,2,true,0), (6,1,false,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf78f6467ac8da5c1) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8563025c2a765bba : Universal (edge cd877465d9242c584) 19 :=
  combine_pieces cd877465d9242c584 cd99326aba692e53b cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @cf7150ffc3ef66dd9) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem cf823479754016511 : PortOrder.Middle (edge c7b2bc37d1ce531d8) 31 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7b2bc37d1ce531d8) c8f78a10401722df6 31 13 19 {2}
    [(1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (15,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7b2bc37d1ce531d8) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c28fdd9e805e04b80 : Universal (edge c706d03430b754cf3) 18 :=
  combine_pieces c706d03430b754cf3 c34c77c07615c167f cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @c447d511931adee0e) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem cbe82d94b6be95f35 : PortOrder.Middle (edge c1bc9241ba17828aa) 36 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1bc9241ba17828aa) c63f68e4fceee45b4 36 16 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (16,2,true,0), (6,1,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1bc9241ba17828aa) (edge c4781a4657d72e7b6) c63f68e4fceee45b4 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4c7e1e6eac9f0b2a : Universal (edge cbedae3a802d54e8a) 20 :=
  combine_pieces cbedae3a802d54e8a ce9af69de960b759d cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c646aba2f924ef0ef) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c1a6619342f50dfac : PortOrder.Middle (edge c74997b307d6a69c3) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c74997b307d6a69c3) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (5,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c74997b307d6a69c3) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca9da1de5e8e89b41 : PortOrder.Middle (edge c3db6b6dee3ad21ea) 19 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3db6b6dee3ad21ea) cdbcea6381b09b74b 19 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,2,false,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3db6b6dee3ad21ea) (edge c4781a4657d72e7b6) cdbcea6381b09b74b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c1c09f131d388aa43 : Rule (edge c3db6b6dee3ad21ea) :=
  labelled_rule c3db6b6dee3ad21ea c506505ea77394bb5 c4eafed978825b594 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c2ef08a4fb8eb5687) (by decide) (by decide)

def ca5b97de836a1680c : Rule (edge c3db6b6dee3ad21ea) :=
  labelled_rule c3db6b6dee3ad21ea c35e35df2879ba257 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c27f054235d06bcd4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c63258706d0bf3762 : PortOrder.Middle (edge c26894e04b8744ef7) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c26894e04b8744ef7) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (17,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c26894e04b8744ef7) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c86a7d59fee5e31f5 : Universal (edge cd1b830cbad242aab) 19 :=
  combine_pieces cd1b830cbad242aab cd093824c7f2b71d4 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    11 11 (by exact @ce70bf4a9cbcb9fb3) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c01e69725769f1c48 : PortOrder.Middle (edge c5c284ce6d01ebc9d) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5c284ce6d01ebc9d) c8f78a10401722df6 31 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,12,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (15,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5c284ce6d01ebc9d) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c301a25e93d12f466 : Universal (edge cbb98282ac63f2313) 18 :=
  combine_pieces cbb98282ac63f2313 c76b95ea9798f1d77 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @caf504c8456b2e142) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem cd1d0232039f56105 : PortOrder.Middle (edge c12c874663d71969b) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c12c874663d71969b) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (17,2,true,0), (6,1,false,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c12c874663d71969b) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8e0428d447d95f95 : Universal (edge c9663f3ed201ef7ce) 20 :=
  combine_pieces c9663f3ed201ef7ce cbe4d9ce4104b0097 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c2fafef53a9c78988) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem ce22935cc69b275d1 : Universal (edge c40176e757bf1fa88) 15 :=
  combine_pieces c40176e757bf1fa88 cbe4d9ce4104b0097 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @c2fafef53a9c78988) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ca0de7d67038e908a : PortOrder.Middle (edge c7012271704411f93) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7012271704411f93) c5afc5576b33e8d31 37 16 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (18,2,true,0), (6,1,false,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7012271704411f93) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2daa248852d3771f : PortOrder.Middle (edge cd1a17486f676406e) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd1a17486f676406e) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (16,2,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd1a17486f676406e) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5f4c030bbec6e65c : Universal (edge c3e161ba37a322aa2) 19 :=
  combine_pieces c3e161ba37a322aa2 c9ad7ed5b4c7396e6 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c520af80322035608) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem c1ac4844b22ac272b : PortOrder.Middle (edge ccc0385259c18dbe2) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccc0385259c18dbe2) c8f78a10401722df6 31 12 17 {2}
    [(1,2,true,0), (15,2,true,0), (0,1,false,0), (6,0,true,0), (11,0,true,0), (7,6,false,0), (12,11,false,0), (8,7,true,0), (9,7,true,0), (10,7,true,0), (13,12,true,0), (14,12,true,0), (16,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccc0385259c18dbe2) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce4c5f29dfdb013db : Universal (edge c4357798c6d17d450) 18 :=
  combine_pieces c4357798c6d17d450 c8751ee0c1ef07142 cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @c88f2e7a342921fa6) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem cea70d87556b6f89d : PortOrder.Middle (edge c5c94486b2743cac6) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5c94486b2743cac6) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (18,2,true,0), (6,1,false,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5c94486b2743cac6) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1f19f737b3b8a450 : Universal (edge c439376c0778643ec) 20 :=
  combine_pieces c439376c0778643ec cad89ecb1aec69bfa cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @ca15585c3e067d6b0) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

theorem cadf909d30b3ef30d : PortOrder.Middle (edge ca1cbb52373c0ec21) 21 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca1cbb52373c0ec21) c10c7678017baaeda 21 6 10 {2}
    [(1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,2,true,0), (6,1,true,0), (12,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (13,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca1cbb52373c0ec21) (edge c4781a4657d72e7b6) c10c7678017baaeda {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3cc502c2d1be838b : Universal (edge c2ce5536abc9dbf88) 15 :=
  combine_pieces c2ce5536abc9dbf88 cad89ecb1aec69bfa ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @ca15585c3e067d6b0) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c3c5dced1909c523b : Universal (edge c3fe5b080b24bc5d5) 14 :=
  combine_pieces c3fe5b080b24bc5d5 c4db1e45658ea882f ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @c2080e6c5289906f0) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c38ab60a5c4df0770 : PortOrder.Middle (edge c01584f1fd4c683eb) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c01584f1fd4c683eb) c5afc5576b33e8d31 37 16 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (19,2,true,0), (6,1,false,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c01584f1fd4c683eb) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3a79921b34e14f2a : PortOrder.Middle (edge c284a3ebc60b126da) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c284a3ebc60b126da) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (16,2,false,0), (17,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,false,0), (15,13,false,0), (18,2,false,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c284a3ebc60b126da) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c01f2ca5501ee84ab : PortOrder.Middle (edge c8eb08699f4cae51f) 21 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8eb08699f4cae51f) c10c7678017baaeda 21 6 10 {2}
    [(1,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,2,true,0), (6,1,true,0), (12,2,true,0), (13,2,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8eb08699f4cae51f) (edge c4781a4657d72e7b6) c10c7678017baaeda {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c17e07664f877182d : Rule (edge ce42b50fba9edf8a4) :=
  labelled_rule ce42b50fba9edf8a4 cb3f94e0cb203d394 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 3 (by exact @c3887bd46fdd8d8c0) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s103cap (r t : ℕ) : s103cost r t≤1 := by
  have core : s103coreCost t≤0 := by unfold s103coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s103coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s103cost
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

theorem c19570763b2379037 : PortOrder.Middle (edge c23c26e447ae3a9fb) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c23c26e447ae3a9fb) c2c396c12de8be297 21 8 10 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,false,0), (11,9,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c23c26e447ae3a9fb) (edge c4781a4657d72e7b6) c2c396c12de8be297 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce8a7bc857673aee8 : Universal (edge cbe5b1f3b62752202) 12 :=
  combine_pieces cbe5b1f3b62752202 ce7947ca6cbb01957 c4c0f2f15f3e78e60 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6]).get
    8 7 (by exact @c6e65cb480d534c6c) (by exact @ccb0a444d8fac8776) (by decide) (by decide)

theorem cfb54f6c4ce8313e4 : Universal (edge cf849afa5c5899eb0) 13 :=
  combine_pieces cf849afa5c5899eb0 ce7947ca6cbb01957 c11f0cd5e15ae5cd9 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 8 (by exact @c6e65cb480d534c6c) (by exact @c96cb1afc67101be1) (by decide) (by decide)

def ca05863d2a52eda66 : Rule (edge cf9bd04bf4d18aec9) :=
  labelled_rule cf9bd04bf4d18aec9 ca24d3cf57f767099 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 1 (by exact @cae7a8b90c40856cb) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c1231396a9a04a1ab : Rule (edge cf9bd04bf4d18aec9) :=
  labelled_rule cf9bd04bf4d18aec9 cf9e51154440d5a8e ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5]).get
    8 4 (by exact @cb6d2cec1f92adbf9) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem ca40fdd3279c1ee89 : Universal (edge c9515250e5913e04d) 10 :=
  combine_pieces c9515250e5913e04d cc501c2174f8d5983 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6]).get
    10 2 (by exact @cdd3802a7ae7397f7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

noncomputable def c0f6e23dc787f8d03 : PortOrder.Rule (edge c514858d3d2ea89de) :=
  PortOrder.labelled c514858d3d2ea89de (PortOrder.four 0 9 3 1) (PortOrder.four 0 11 4 1) (PortOrder.four 0 11 13 13)
    (PortOrder.forests c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c16fbc3e4c67d8a26) (by exact @cad6b16d14ebaaee9) (by exact @cd06fbaed28e3fe49))
    cb081cffed5fd7ef8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c514858d3d2ea89de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6) p)) (cb081cffed5fd7ef8 e.1) (cb081cffed5fd7ef8 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3893b8d74b6b88cc : PortOrder.Rule (edge c514858d3d2ea89de) :=
  PortOrder.labelled c514858d3d2ea89de (PortOrder.four 0 9 3 1) (PortOrder.four 0 11 4 1) (PortOrder.four 0 11 14 10)
    (PortOrder.forests c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c16fbc3e4c67d8a26) (by exact @cad6b16d14ebaaee9) (by exact @cd06fbaed28e3fe49))
    cb081cffed5fd7ef8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c514858d3d2ea89de.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c6b1cd4ace2d27a7f c6908af8c87dfe9b6 c4781a4657d72e7b6) p)) (cb081cffed5fd7ef8 e.1) (cb081cffed5fd7ef8 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,true), (true,false)] (by decide) (by decide) (by decide) (by decide)

theorem ce10fa17fbe154609 : PortOrder.Middle (edge caaa6dadfcdc068ae) 30 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge caaa6dadfcdc068ae) c28ee27672f087794 30 12 16 {0}
    [(2,0,true,0), (13,0,true,0), (14,0,true,0), (1,2,false,0), (4,1,true,0), (9,1,true,0), (5,4,false,0), (10,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,10,false,0), (12,10,false,0), (3,2,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caaa6dadfcdc068ae) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbfd317775df511cc : Universal (edge cf4fe483ad889e404) 17 :=
  combine_pieces cf4fe483ad889e404 c374ea804dc5f61e8 c6b1cd4ace2d27a7f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @c03a587cda1922bd4) (by exact @c16fbc3e4c67d8a26) (by decide) (by decide)

theorem c5cadba57e217bbab : PortOrder.Middle (edge c02a4b64662278892) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c02a4b64662278892) c4c8c5868e21a8874 18 8 9 {0}
    [(2,0,true,0), (8,0,true,0), (9,0,true,0), (1,2,false,0), (4,1,true,0), (5,4,true,0), (6,5,false,0), (7,5,false,0), (10,0,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c02a4b64662278892) (edge c4781a4657d72e7b6) c4c8c5868e21a8874 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc2fafb646ea04c6c : Rule (edge c02a4b64662278892) :=
  labelled_rule c02a4b64662278892 cbae3feb513102b2d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    11 1 (by exact @ca0d623bc6f942077) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c61d31fc7163e81db : Rule (edge c02a4b64662278892) :=
  labelled_rule c02a4b64662278892 cbf2b5a4d7d21c3f7 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6]).get
    10 4 (by exact @c9aa29730e8345beb) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c325774ae1f0b25e4 : Universal (edge c6bccaa2177a46806) 12 :=
  combine_pieces c6bccaa2177a46806 c022065b67ed3d127 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @c18939614f8401a43) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c1e7b67e1177447e0 : PortOrder.Middle (edge c565bf87aed9999c1) 32 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c565bf87aed9999c1) c35af190439e57325 32 14 17 {0}
    [(2,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,2,false,0), (4,1,true,0), (9,1,true,0), (5,4,false,0), (10,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,10,false,0), (12,10,false,0), (16,0,true,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c565bf87aed9999c1) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c05f960d58ff4d8e0 : Universal (edge c63f8e50ad86fc246) 18 :=
  combine_pieces c63f8e50ad86fc246 c1a9df543aa35038f c6b1cd4ace2d27a7f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @c3dda2763781a6e5d) (by exact @c16fbc3e4c67d8a26) (by decide) (by decide)

theorem c74cd75039fddb93f : PortOrder.Middle (edge c4e87b02561fa946d) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4e87b02561fa946d) c0b93d3bb2065d7fd 21 9 10 {0}
    [(2,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (1,2,false,0), (4,1,true,0), (5,4,true,0), (6,5,false,0), (7,5,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4e87b02561fa946d) (edge c4781a4657d72e7b6) c0b93d3bb2065d7fd {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf0be916421cc950a : PortOrder.Middle (edge c4efce6a3164c1c0c) 34 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4efce6a3164c1c0c) c5a794ffd77619b57 34 14 18 {0}
    [(2,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,2,false,0), (4,1,true,0), (9,1,true,0), (5,4,false,0), (10,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,10,false,0), (12,10,false,0), (3,2,true,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4efce6a3164c1c0c) (edge c4781a4657d72e7b6) c5a794ffd77619b57 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9ba678edc2074352 : PortOrder.Middle (edge ca428f25f95da1f39) 32 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca428f25f95da1f39) cf6e6bcfb9f59ea8a 32 12 17 {0}
    [(2,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (1,2,false,0), (3,1,true,0), (8,1,true,0), (4,3,false,0), (9,8,true,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,9,false,0), (11,9,false,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca428f25f95da1f39) (edge c4781a4657d72e7b6) cf6e6bcfb9f59ea8a {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2638329ca749be5a : Universal (edge c8dbef800d219f0f2) 18 :=
  combine_pieces c8dbef800d219f0f2 c66fe8c4eedcf99b7 c6b1cd4ace2d27a7f ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @c05e2d8f6662d9e7a) (by exact @c16fbc3e4c67d8a26) (by decide) (by decide)

theorem cf6fab7fdd65503a8 : PortOrder.Middle (edge c101c4301e13bcf2f) 36 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c101c4301e13bcf2f) cab8b0231d563b825 36 14 19 {0}
    [(2,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,2,false,0), (3,2,true,0), (4,1,true,0), (9,1,true,0), (5,4,false,0), (10,9,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (11,10,false,0), (12,10,false,0), (17,0,true,0), (18,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c101c4301e13bcf2f) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c999d898306193599 : Rule (edge c315fd6bd0c94539e) :=
  labelled_rule c315fd6bd0c94539e c506505ea77394bb5 ce59e31847e1f653d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c8ab1494ae5d00ea0) (by decide) (by decide)

theorem c5e9c603c2b62c141 : PortOrder.Middle (edge c4dec772117dcb822) 25 11 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4dec772117dcb822) c1b73ed734be50cd4 25 11 12 {0}
    [(2,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (1,2,false,0), (4,1,true,0), (5,4,true,0), (6,5,false,0), (7,5,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4dec772117dcb822) (edge c4781a4657d72e7b6) c1b73ed734be50cd4 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd74d5bb28ee79c54 : Universal (edge ce417894094dd3cb9) 12 :=
  combine_pieces ce417894094dd3cb9 c1812c95664419352 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @c19cba792a7100095) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem ccda677702de27eb5 : PortOrder.Middle (edge c5c61ef66b576b492) 29 13 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5c61ef66b576b492) c8827519ce6d61d43 29 13 14 {0}
    [(2,0,true,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,2,false,0), (4,1,true,0), (5,4,true,0), (6,5,false,0), (7,5,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5c61ef66b576b492) (edge c4781a4657d72e7b6) c8827519ce6d61d43 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c54df2e6ffcca6324 : Universal (edge c9b50abb9f9a6036d) 14 :=
  combine_pieces c9b50abb9f9a6036d c1812c95664419352 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    8 8 (by exact @c19cba792a7100095) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c7c6174096ff0cc49 : PortOrder.Middle (edge c353dd986b1952a4e) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c353dd986b1952a4e) c089e079d809f460f 29 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (4,2,true,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c353dd986b1952a4e) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce33343c65e43c35a : PortOrder.Middle (edge cf46b7c17c8303269) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf46b7c17c8303269) c3b9f811026f01dd6 17 8 8 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (5,2,true,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf46b7c17c8303269) (edge c4781a4657d72e7b6) c3b9f811026f01dd6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf811b01bba42d475 : Rule (edge cf46b7c17c8303269) :=
  labelled_rule cf46b7c17c8303269 c6908af8c87dfe9b6 c301488107154d758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 9 (by exact @cad6b16d14ebaaee9) (by exact @cb3f12bccd8d8bfc8) (by decide) (by decide)

theorem cf551b32395c389c2 : PortOrder.Middle (edge cfad84ccdea60962d) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfad84ccdea60962d) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (5,2,true,0), (6,1,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfad84ccdea60962d) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c746a9fbf62622fc0 : Universal (edge cb52c70a883d76772) 18 :=
  combine_pieces cb52c70a883d76772 cd00ea474f73d8fc9 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @ce788717c6c30f859) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c9b69d1178e00c85d : PortOrder.Middle (edge c8e6e14364be6a688) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8e6e14364be6a688) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (16,2,true,0), (6,1,false,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8e6e14364be6a688) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c611fff379b163b8a : Universal (edge c228d98e1019a8e25) 19 :=
  combine_pieces c228d98e1019a8e25 cd99326aba692e53b c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @cf7150ffc3ef66dd9) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem cee34adef838cb3d6 : PortOrder.Middle (edge c8ca2af42948029d5) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8ca2af42948029d5) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (6,1,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8ca2af42948029d5) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c083c4ad69780ab11 : Universal (edge c219a7375261c638f) 20 :=
  combine_pieces c219a7375261c638f ce9af69de960b759d c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c646aba2f924ef0ef) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem ccc501b1da0edcc4c : PortOrder.Middle (edge c1954baa44a2837a8) 38 17 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1954baa44a2837a8) c1a58440083c81d7f 38 17 22 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,false,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (18,2,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1954baa44a2837a8) (edge c4781a4657d72e7b6) c1a58440083c81d7f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca24a20ebe9175e35 : PortOrder.Middle (edge c6d75e09cc569ae0d) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6d75e09cc569ae0d) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (5,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6d75e09cc569ae0d) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c74368ef2e8b751ef : PortOrder.Middle (edge c49b623fbd58a9c73) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c49b623fbd58a9c73) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (17,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c49b623fbd58a9c73) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4e34030e721e1101 : Universal (edge c355286d945053c4f) 19 :=
  combine_pieces c355286d945053c4f cd093824c7f2b71d4 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    11 11 (by exact @ce70bf4a9cbcb9fb3) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c40426d8737fdc10b : PortOrder.Middle (edge c3306cf94075b5ad1) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3306cf94075b5ad1) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (18,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3306cf94075b5ad1) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cec9c7d8a1559eae7 : Universal (edge cc1a88284ed572e4f) 20 :=
  combine_pieces cc1a88284ed572e4f cbe4d9ce4104b0097 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c2fafef53a9c78988) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c26407a4e51bb4c83 : PortOrder.Middle (edge cb4ff5f49a4ae409b) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb4ff5f49a4ae409b) c5afc5576b33e8d31 37 16 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (6,1,false,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb4ff5f49a4ae409b) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c72a901e823fe39d5 : PortOrder.Middle (edge c194df2743b311738) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c194df2743b311738) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (16,2,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c194df2743b311738) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2ab3efc89abef4aa : Universal (edge cfa99e905ae8153f6) 19 :=
  combine_pieces cfa99e905ae8153f6 c9ad7ed5b4c7396e6 c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c520af80322035608) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem c4a3534969b7303f2 : PortOrder.Middle (edge c783d251e27b01a5e) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c783d251e27b01a5e) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (14,13,true,0), (15,13,true,0), (16,2,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c783d251e27b01a5e) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cdb358c6b825e8c3a : Universal (edge c0020c9155d60b216) 20 :=
  combine_pieces c0020c9155d60b216 cad89ecb1aec69bfa c5b2e08420dea69ba ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @ca15585c3e067d6b0) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem s104cap (r t : ℕ) : s104cost r t≤1 := by
  have core : s104coreCost t≤0 := by unfold s104coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s104coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s104cost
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

theorem cb6c8fd2dbd7322eb : PortOrder.Middle (edge c051198d31f39f185) 21 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c051198d31f39f185) c2c396c12de8be297 21 8 10 {1}
    [(0,1,false,0), (3,0,true,0), (8,0,true,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (10,8,false,0), (11,8,false,0), (2,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c051198d31f39f185) (edge c4781a4657d72e7b6) c2c396c12de8be297 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cec5b66470580bc69 : Universal (edge c3ea16248a07e8794) 14 :=
  combine_pieces c3ea16248a07e8794 c374ea804dc5f61e8 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @c03a587cda1922bd4) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c2903fbd22205670d : Universal (edge c74f68d1b0d3d9d1a) 15 :=
  combine_pieces c74f68d1b0d3d9d1a c1a9df543aa35038f ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @c3dda2763781a6e5d) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem ca37a64591b2b7b97 : PortOrder.Middle (edge c64b35a2cbb4170d0) 29 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c64b35a2cbb4170d0) cfad6b713c539346d 29 12 14 {2}
    [(0,2,false,0), (1,2,false,0), (8,0,true,0), (9,0,true,0), (10,0,true,0), (11,0,true,0), (12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (4,1,true,0), (5,4,false,0), (6,4,false,0), (7,4,false,0), (3,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c64b35a2cbb4170d0) (edge c4781a4657d72e7b6) cfad6b713c539346d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c68c274176a7754f2 : Universal (edge cd529b02a2beb92de) 15 :=
  combine_pieces cd529b02a2beb92de c4647758bfd2e658d c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    11 8 (by exact @ca11e5c6b4b05dd2c) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem cea330de1c1f4b920 : Universal (edge c6632dd6f3e22160b) 17 :=
  combine_pieces c6632dd6f3e22160b c2173d6f991883e70 cae44a7f27cdab4cf ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c7296313d02fa6288) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

theorem cb25eb1b9f955266a : Universal (edge cc6ad658a22d40bb7) 14 :=
  combine_pieces cc6ad658a22d40bb7 c251688b601cfb0ee c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    10 8 (by exact @c353ffd9bbcddf76e) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c1cdea13b5c963df4 : PortOrder.Middle (edge c56a6e71f0eecb950) 29 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c56a6e71f0eecb950) c089e079d809f460f 29 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,true,0), (6,1,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c56a6e71f0eecb950) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c92ffdbd92fcafb8e : PortOrder.Middle (edge c3d23cf66df92ad67) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3d23cf66df92ad67) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,true,0), (6,1,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3d23cf66df92ad67) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c64166c6fdc014f83 : PortOrder.Middle (edge c9ae237a00434e3ce) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9ae237a00434e3ce) ce1818aa41ecf3b9a 33 14 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,true,0), (6,1,false,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9ae237a00434e3ce) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2c29500a20fce6bf : PortOrder.Middle (edge c12e318004844fdfa) 30 12 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c12e318004844fdfa) c8f78a10401722df6 30 12 19 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (13,11,true,0), (14,11,true,0), (4,2,true,0), (5,2,true,0), (15,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c12e318004844fdfa) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c37e3dff3202c75e2 : Universal (edge cbaa76f6514bb8fc9) 18 :=
  combine_pieces cbaa76f6514bb8fc9 c34c77c07615c167f c371e9bae887f7830 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @c447d511931adee0e) (by exact @c3f063347db3f83ef) (by decide) (by decide)

theorem cf11d2eee3133ba96 : Universal (edge cc65fd127375c45b2) 17 :=
  combine_pieces cc65fd127375c45b2 ce9af69de960b759d cae44a7f27cdab4cf ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8]).get
    14 8 (by exact @c646aba2f924ef0ef) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

theorem c78db29569d15fdc8 : PortOrder.Middle (edge c178cf110de70707b) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c178cf110de70707b) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c178cf110de70707b) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccc6da14ce628dfc5 : PortOrder.Middle (edge c897fe11705762e49) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c897fe11705762e49) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,2,true,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c897fe11705762e49) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfdf6110c539c953f : PortOrder.Middle (edge c534d01f90cab0c2d) 30 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c534d01f90cab0c2d) c8f78a10401722df6 30 12 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (15,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c534d01f90cab0c2d) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfdebba332e6d802b : Universal (edge c356460431b2ea74e) 18 :=
  combine_pieces c356460431b2ea74e c76b95ea9798f1d77 c371e9bae887f7830 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @caf504c8456b2e142) (by exact @c3f063347db3f83ef) (by decide) (by decide)

theorem c2fe7e1efd6408272 : PortOrder.Middle (edge c0ae2db9b27b12abb) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0ae2db9b27b12abb) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,true,0), (6,1,false,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0ae2db9b27b12abb) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c094952fd59c96cdc : PortOrder.Middle (edge c37f6d47999416360) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c37f6d47999416360) c5afc5576b33e8d31 37 16 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,true,0), (6,1,false,0), (19,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c37f6d47999416360) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc3feff1cbd2a0fab : PortOrder.Middle (edge ceaa33dc9d58064fd) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ceaa33dc9d58064fd) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,2,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ceaa33dc9d58064fd) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1acd913f954c28e6 : PortOrder.Middle (edge c6eb19e1189bfc3c5) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6eb19e1189bfc3c5) c8f78a10401722df6 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (5,2,true,0), (15,2,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6eb19e1189bfc3c5) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6f8f2e6c02c38882 : Universal (edge caf9be37b68468d69) 18 :=
  combine_pieces caf9be37b68468d69 c8751ee0c1ef07142 c371e9bae887f7830 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 5, .inl 6]).get
    11 11 (by exact @c88f2e7a342921fa6) (by exact @c3f063347db3f83ef) (by decide) (by decide)

theorem cd6b87815f31d7bab : PortOrder.Middle (edge cef1a083b8ffad7f5) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cef1a083b8ffad7f5) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,2,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cef1a083b8ffad7f5) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s105cap (r t : ℕ) : s105cost r t≤1 := by
  have core : s105coreCost t≤0 := by unfold s105coreCost; omega
  by_cases enough : 6≤r+2*t+1
  · have fallback : max (s105coreCost t) (6-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s105cost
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

theorem c4c578831f3d6b579 : PortOrder.Middle (edge c2bace745ad1049ea) 20 7 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2bace745ad1049ea) c02926a4146d25537 20 7 10 {8}
    [(0,8,false,0), (1,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2bace745ad1049ea) (edge c4781a4657d72e7b6) c02926a4146d25537 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0a8945bfbdeabd10 : Universal (edge c5db4ec8ebf4466b2) 13 :=
  combine_pieces c5db4ec8ebf4466b2 c08cf7cd95e9b61f8 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @cec8fcd7eb4af990e) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cfa0f0036293781ca : Universal (edge ccfa5e1d2d4340ace) 24 := by
  intro V _ R ht size
  exact c584beba82d5c2278.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c94f796985faf107b : Universal (edge cbecc61c0543bf7a8) 26 := by
  intro V _ R ht size
  exact cd676f594e1921ba3.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb227732ed970d5c2 : Universal (edge c68de8a2bc568ac26) 28 := by
  intro V _ R ht size
  exact c55c8b2277ece4418.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c55e51dd6b8d2c12a : Universal (edge cc9e087452b7c739e) 30 := by
  intro V _ R ht size
  exact c3385a00d4b4e1ee9.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c1494f621d4609925 : Universal (edge c9400684f23ed9a04) 32 := by
  intro V _ R ht size
  exact c0f3e855d94495a88.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c1b932bcc8733de66 : Universal (edge c529e594181ee676c) 34 := by
  intro V _ R ht size
  exact c539b23435100b251.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c928408b3f9804844 : Universal (edge cfa7495b5a2bb0110) 36 := by
  intro V _ R ht size
  exact cd2da273ac64d9899.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd4ab9edd73ed6640 : Universal (edge c1d2f68c714e83421) 38 := by
  intro V _ R ht size
  exact ce40ab8b1cacd0f2f.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c159a755661edb80b : PortOrder.Middle (edge cb61b00cc9eb67493) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb61b00cc9eb67493) c089e079d809f460f 29 12 15 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb61b00cc9eb67493) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce68eeb7faf0a8185 : PortOrder.Middle (edge c3985d3a73448cb44) 17 8 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3985d3a73448cb44) c3b9f811026f01dd6 17 8 8 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3985d3a73448cb44) (edge c4781a4657d72e7b6) c3b9f811026f01dd6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc3638b52a3f893d0 : Rule (edge c3985d3a73448cb44) :=
  labelled_rule c3985d3a73448cb44 c3b73152d7b43a685 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c9c0bc54dad6fb3a9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6e3ecd50ac1f4770 : Rule (edge c3985d3a73448cb44) :=
  labelled_rule c3985d3a73448cb44 c4781a4657d72e7b6 ca949b90d7092ff8e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c96d143afbb854af7) (by decide) (by decide)

def ce8ffadbe2ffee7e1 : Rule (edge c3985d3a73448cb44) :=
  labelled_rule c3985d3a73448cb44 c3dcd9d8a3997b537 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @cef15c49437f331d7) (by exact @c23283b870e88006f) (by decide) (by decide)

def c1a0ce8f6e70ae7e7 : Rule (edge c3985d3a73448cb44) :=
  labelled_rule c3985d3a73448cb44 c333a878e83ea8d96 c301488107154d758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @c23283b870e88006f) (by exact @cb3f12bccd8d8bfc8) (by decide) (by decide)

def c05d76d22d664c239 : Rule (edge c04397e4efe1480f8) :=
  labelled_rule c04397e4efe1480f8 c506505ea77394bb5 ca949b90d7092ff8e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c96d143afbb854af7) (by decide) (by decide)

def cd351e2e728e9fbb3 : Rule (edge c04397e4efe1480f8) :=
  labelled_rule c04397e4efe1480f8 c333a878e83ea8d96 c346205c5638df694 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c53a20569d2f022da) (by decide) (by decide)

theorem c849cffce7836519a : PortOrder.Middle (edge c26af474c4c081179) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c26af474c4c081179) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c26af474c4c081179) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ccbc6199212274a93 : Rule (edge cc8927eee46669040) :=
  labelled_rule cc8927eee46669040 c3dcd9d8a3997b537 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3)]).get
    9 4 (by exact @cef15c49437f331d7) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem ce80cd8adde263f93 : PortOrder.Middle (edge c67f923d1ac9619eb) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c67f923d1ac9619eb) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c67f923d1ac9619eb) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf9aeb3b0fb2c07c3 : Rule (edge ce5d950cbcc79f4cf) :=
  labelled_rule ce5d950cbcc79f4cf c3dcd9d8a3997b537 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4)]).get
    9 5 (by exact @cef15c49437f331d7) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cc99125c50c55e17e : PortOrder.Middle (edge c0bc12ef44ced6392) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0bc12ef44ced6392) c2d5a1d065baed4d5 35 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0bc12ef44ced6392) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c499dcb4cdd8122d4 : Rule (edge cc41363786ce8c3c1) :=
  labelled_rule cc41363786ce8c3c1 c3dcd9d8a3997b537 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    9 6 (by exact @cef15c49437f331d7) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c392740aa64f02617 : PortOrder.Middle (edge cc825d6ec5e2e573e) 37 17 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc825d6ec5e2e573e) c5afc5576b33e8d31 37 17 22 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (17,2,true,0), (18,2,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc825d6ec5e2e573e) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3d44a6b914aa2f3c : Rule (edge c2b10106cd987f30d) :=
  labelled_rule c2b10106cd987f30d c3dcd9d8a3997b537 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    9 7 (by exact @cef15c49437f331d7) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ce47d1a1c483c44ab : PortOrder.Middle (edge ca13255be86a05391) 31 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca13255be86a05391) ca19edd503e3ee101 31 13 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca13255be86a05391) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c68c0ac0f09e09add : PortOrder.Middle (edge cb9a8957b411afdaf) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb9a8957b411afdaf) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb9a8957b411afdaf) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c91aa251ac725bf56 : Universal (edge ca4809ba03a94bd29) 14 :=
  combine_pieces ca4809ba03a94bd29 cd093824c7f2b71d4 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    11 6 (by exact @ce70bf4a9cbcb9fb3) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c99a15f4b3784ae40 : PortOrder.Middle (edge ce22a06ef48cb74f7) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce22a06ef48cb74f7) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce22a06ef48cb74f7) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb9d290e0207d577b : PortOrder.Middle (edge c53bbd57c0fe3a80e) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c53bbd57c0fe3a80e) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c53bbd57c0fe3a80e) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1f07dafbfb1790ea : Universal (edge c202bf123ca50b350) 9 :=
  combine_pieces c202bf123ca50b350 c3dcd9d8a3997b537 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @cef15c49437f331d7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c79fca7d195f5c3ea : Universal (edge c557178a338120e58) 14 :=
  combine_pieces c557178a338120e58 c9ad7ed5b4c7396e6 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7]).get
    12 6 (by exact @c520af80322035608) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem s106cap (r t : ℕ) : s106cost r t≤0 := by
  have core : s106coreCost t≤0 := by unfold s106coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s106coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s106cost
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

theorem c54ca0b90f07bc171 : PortOrder.Middle (edge cb6e597e953746753) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb6e597e953746753) c829039d73d15c036 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (4,2,true,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb6e597e953746753) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca6c91fb2343b6ade : Universal (edge c9aa9321d54bd9b06) 11 :=
  combine_pieces c9aa9321d54bd9b06 cf5632e1bb56aa90b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c9f4fcc92d1426a6a) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc71caf1e73546b0a : Rule (edge cb6e597e953746753) :=
  labelled_rule cb6e597e953746753 c4781a4657d72e7b6 c3825cea2b8351be3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @c57754b05da5eabd9) (by decide) (by decide)

theorem c7796bc3fee9f5d19 : PortOrder.Middle (edge cf2d9b1ab54d80666) 19 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf2d9b1ab54d80666) cf8893fdf69daad6d 19 9 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf2d9b1ab54d80666) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc074615fa8c2bade : Universal (edge c8a45564167338d46) 10 :=
  combine_pieces c8a45564167338d46 c2c3ea2bc4827f065 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c1e760ec4e646b969) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce7cb14d8fba470e8 : Rule (edge cf2d9b1ab54d80666) :=
  labelled_rule cf2d9b1ab54d80666 c506505ea77394bb5 c3825cea2b8351be3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c57754b05da5eabd9) (by decide) (by decide)

theorem c3f2185480de078b3 : Universal (edge c9ac99c6031e78e06) 10 :=
  LeafCertificates.relabel c9ac99c6031e78e06 cf5632e1bb56aa90b ([7, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c9f4fcc92d1426a6a) (by decide)

theorem c809b8216855a1eec : Universal (edge c09f9f82a6b706b31) 13 :=
  combine_pieces c09f9f82a6b706b31 cae44a7f27cdab4cf cda72a46e75f1e7c7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 8 (by exact @ca6fc69eb2a5240a9) (by exact @c0588ea3aa35d3def) (by decide) (by decide)

noncomputable def c570da7ccf99387e7 : PortOrder.Rule (edge cc150f8609ae7d8a6) :=
  PortOrder.labelled cc150f8609ae7d8a6 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc150f8609ae7d8a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd2d3b4f54ec7789 : PortOrder.Rule (edge c9e5e44fbfaab0ccc) :=
  PortOrder.labelled c9e5e44fbfaab0ccc (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c2a87e7351c1c425f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e5e44fbfaab0ccc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a87e7351c1c425f c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c03a82f557cb6fa96 : PortOrder.Rule (edge c1478bb89d3d9812a) :=
  PortOrder.labelled c1478bb89d3d9812a (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c2a87e7351c1c425f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1478bb89d3d9812a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a87e7351c1c425f c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd735464c3a1c5c9b : PortOrder.Rule (edge cedb30dbd83d38352) :=
  PortOrder.labelled cedb30dbd83d38352 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c2a87e7351c1c425f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cedb30dbd83d38352.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a87e7351c1c425f c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c289a0969b6022dac : PortOrder.Rule (edge c2a86693c7fa52b54) :=
  PortOrder.labelled c2a86693c7fa52b54 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c2a87e7351c1c425f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2a86693c7fa52b54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a87e7351c1c425f c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1d4fc87e88f68ba6 : PortOrder.Middle (edge cf4277a98edca5bf3) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf4277a98edca5bf3) ca19edd503e3ee101 31 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (16,12,false,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf4277a98edca5bf3) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7302be0188b3c268 : Universal (edge c4a0a02743b81296a) 18 :=
  combine_pieces c4a0a02743b81296a cae44a7f27cdab4cf c8c1e067174c1e735 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @ca6fc69eb2a5240a9) (by exact @c9cebb05787a7cf8e) (by decide) (by decide)

def cfeab828cf033d4d5 : Rule (edge ca7709a376128da87) :=
  labelled_rule ca7709a376128da87 c4038fb9b25c265fd c301488107154d758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @cb3f12bccd8d8bfc8) (by decide) (by decide)

def c8b436dffd58ec1d0 : Rule (edge ce2c662283fe86cce) :=
  labelled_rule ce2c662283fe86cce c4038fb9b25c265fd c346205c5638df694 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c53a20569d2f022da) (by decide) (by decide)

theorem c8da67c9c75be70f6 : PortOrder.Middle (edge c5c31aea281139da5) 33 14 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5c31aea281139da5) ce1818aa41ecf3b9a 33 14 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (17,12,false,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5c31aea281139da5) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4b38242aca8ad283 : Universal (edge c20c2d703b1aadbc9) 19 :=
  combine_pieces c20c2d703b1aadbc9 c7517c4eb6b9365ab c2a87e7351c1c425f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 13 (by exact @c33502228f278a7e3) (by exact @c5302852d8f0d7f6d) (by decide) (by decide)

theorem cac9f6cc736a45473 : PortOrder.Middle (edge ca7497f5eabbd9dc4) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca7497f5eabbd9dc4) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (18,12,false,0), (6,1,false,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca7497f5eabbd9dc4) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1c86b71d4d5f0f7a : Universal (edge ca979a63ed3a762f6) 20 :=
  combine_pieces ca979a63ed3a762f6 c69d8d0d152c89ee5 c2a87e7351c1c425f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @c5302852d8f0d7f6d) (by decide) (by decide)

def c648df1936984fe8c : Rule (edge ce2e373aa10311060) :=
  labelled_rule ce2e373aa10311060 c610b7f39ce6e06a1 c301488107154d758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 9 (by exact @c3ce7e2d578d5b7e1) (by exact @cb3f12bccd8d8bfc8) (by decide) (by decide)

theorem c141171e85426abad : PortOrder.Middle (edge c30a055d82c887805) 37 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c30a055d82c887805) cdf0a28acf3bf3a76 37 16 19 {12}
    [(0,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (19,12,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c30a055d82c887805) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cac341a186f3483be : Universal (edge c2206a3a1626080a2) 21 :=
  combine_pieces c2206a3a1626080a2 c014a5221047c15a2 c2a87e7351c1c425f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c5302852d8f0d7f6d) (by decide) (by decide)

def c0756f7691b8e474f : Rule (edge c776f1bd960a6a656) :=
  labelled_rule c776f1bd960a6a656 c8fc51f7eb37c7936 c301488107154d758 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 9 (by exact @c9a42a21c55c730d0) (by exact @cb3f12bccd8d8bfc8) (by decide) (by decide)

theorem c0f9ba19e46939ba1 : PortOrder.Middle (edge ca6f2650024c4d005) 17 6 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca6f2650024c4d005) c6a89fd4fff7b01a3 17 6 8 {7}
    [(0,7,true,0), (8,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,7,false,0), (10,7,false,0), (6,1,false,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca6f2650024c4d005) (edge c4781a4657d72e7b6) c6a89fd4fff7b01a3 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c6629f09e2e1f8caf : Rule (edge ca6f2650024c4d005) :=
  labelled_rule ca6f2650024c4d005 c3df3c67f7614113c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c6f08fb225ee08877) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccfbbd222d9c944db : Rule (edge ca6f2650024c4d005) :=
  labelled_rule ca6f2650024c4d005 c3fe8da7e15fdf1f0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 3 (by exact @c558fe602a45220b3) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def cecccedb12f3f09ba : PortOrder.Rule (edge c15fcf9a07ac1bf26) :=
  PortOrder.labelled c15fcf9a07ac1bf26 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 13 0) (PortOrder.four 15 1 14 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c15fcf9a07ac1bf26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce09692daaf5f9aad : PortOrder.Rule (edge c15fcf9a07ac1bf26) :=
  PortOrder.labelled c15fcf9a07ac1bf26 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 13 0) (PortOrder.four 14 15 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    cfa1e10ad715bb06f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c15fcf9a07ac1bf26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) p)) (cfa1e10ad715bb06f e.1) (cfa1e10ad715bb06f e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdfa3c53ae458017f : PortOrder.Rule (edge cadde8a105fbac48b) :=
  PortOrder.labelled cadde8a105fbac48b (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 13 0) (PortOrder.four 16 1 14 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadde8a105fbac48b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c082fa53b2878a63d : PortOrder.Rule (edge cadde8a105fbac48b) :=
  PortOrder.labelled cadde8a105fbac48b (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 13 0) (PortOrder.four 15 16 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    c579f6436fcfd51a6 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadde8a105fbac48b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a87e7351c1c425f c506505ea77394bb5) p)) (c579f6436fcfd51a6 e.1) (c579f6436fcfd51a6 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c39d0a101d8eea94a : PortOrder.Middle (edge c26fac26e238bb52f) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c26fac26e238bb52f) c6f4c42ad2995fc58 35 15 19 {12}
    [(0,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (18,12,false,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,true,0), (4,2,true,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (5,2,true,0), (6,1,false,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c26fac26e238bb52f) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4f1ac50fbc7d5dad : Universal (edge cbdcacd65ff04e42a) 20 :=
  combine_pieces cbdcacd65ff04e42a c7ee418bb889beef0 c2a87e7351c1c425f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @cb03968306f208b9c) (by exact @c5302852d8f0d7f6d) (by decide) (by decide)

noncomputable def cf1215ff8874b263e : PortOrder.Rule (edge c8da2f8f6c7a99e1a) :=
  PortOrder.labelled c8da2f8f6c7a99e1a (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 14 0) (PortOrder.four 0 18 14 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c9ab6b56db5221a5b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c9ab6b56db5221a5b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @cdeb90fd4d9fa8816) (by exact @c7227043c9b76d235))
    c9d92380f157850c3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8da2f8f6c7a99e1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c9ab6b56db5221a5b c506505ea77394bb5) p)) (c9d92380f157850c3 e.1) (c9d92380f157850c3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9a163f845d288d36 : PortOrder.Rule (edge c8da2f8f6c7a99e1a) :=
  PortOrder.labelled c8da2f8f6c7a99e1a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 16 2 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8da2f8f6c7a99e1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccdfb6e239160e3a4 : PortOrder.Rule (edge c8da2f8f6c7a99e1a) :=
  PortOrder.labelled c8da2f8f6c7a99e1a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 14 16 13 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c5302852d8f0d7f6d) (by exact @c7227043c9b76d235))
    caf7a8efc691396a9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8da2f8f6c7a99e1a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a87e7351c1c425f c506505ea77394bb5) p)) (caf7a8efc691396a9 e.1) (caf7a8efc691396a9 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s107cap (r t : ℕ) : s107cost r t≤0 := by
  have core : s107coreCost t≤0 := by unfold s107coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s107coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s107cost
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

theorem c797e384ac60ac8ef : PortOrder.Middle (edge c7e41a91ea6e72c54) 21 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7e41a91ea6e72c54) c829039d73d15c036 21 9 11 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (0,1,false,0), (7,0,true,0), (8,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (5,2,true,0), (6,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7e41a91ea6e72c54) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce211290e0f76a001 : Universal (edge cf4b86ac02045e7d2) 12 :=
  combine_pieces cf4b86ac02045e7d2 c870a81ec22925dcc c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @ca2a5525ea1edc070) (by exact @c23283b870e88006f) (by decide) (by decide)

def c2067513ce1a2aab6 : Rule (edge c158487cc9ef061db) :=
  labelled_rule c158487cc9ef061db c4781a4657d72e7b6 c2864e79291f26a1a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 12 (by exact @cd06fbaed28e3fe49) (by exact @cee75dd6e71030410) (by decide) (by decide)

theorem cb15b2860ad8d2c34 : PortOrder.Middle (edge cc1eb09c2eaf24d61) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc1eb09c2eaf24d61) c76aa794361948092 18 8 9 {7}
    [(6,7,true,0), (8,7,true,0), (9,7,true,0), (0,6,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (4,2,true,0), (10,7,true,0), (5,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc1eb09c2eaf24d61) (edge c4781a4657d72e7b6) c76aa794361948092 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c075566502e614042 : Universal (edge c0342f7024cccf61d) 10 :=
  combine_pieces c0342f7024cccf61d c56218b167939a546 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c68635c57cc5256da) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ce807378b5e94b983 : Universal (edge c611a26e4e9832102) 10 :=
  combine_pieces c611a26e4e9832102 c3ff229ff4fee737b ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 4 (by exact @ce7a12374f1d9759f) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c63f320ae4b33890e : PortOrder.Middle (edge ca75c793b699a40aa) 16 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca75c793b699a40aa) c406bf5c9e75c1b91 16 7 8 {6}
    [(5,6,true,0), (7,6,true,0), (8,6,true,0), (0,5,false,0), (1,0,true,0), (2,1,false,0), (3,2,true,0), (9,6,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca75c793b699a40aa) (edge c4781a4657d72e7b6) c406bf5c9e75c1b91 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c627e3b529ac7a963 : Rule (edge c1c6e65b93209186f) :=
  labelled_rule c1c6e65b93209186f c6351356dacc92184 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cfd9446e040424ea1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c37b1774ce0a47b2d : Universal (edge c0a760322bbd658a7) 9 :=
  combine_pieces c0a760322bbd658a7 c39922b1b82fd3bdd c33c3500cd4fda069 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 5 (by exact @c066a270a282d42d0) (by exact @c330bc95f390e778f) (by decide) (by decide)

theorem c124ab027531f7844 : Universal (edge c1a78fc991cb1faf1) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c1a78fc991cb1faf1) 24 _ R ht size
  intro U _ R ht size
  exact cbb8e6848457f2b27.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ca6f37abaa3a1ee31 : Universal (edge cccf4c8922b5b40aa) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cccf4c8922b5b40aa) 26 _ R ht size
  intro U _ R ht size
  exact c47bb828acd0876e4.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cfbc5147094a4c219 : PortOrder.Middle (edge c5833cd34e58f882a) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5833cd34e58f882a) c10c8ff9915134db4 28 13 15 {3}
    [(2,3,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,true,0), (0,1,false,0), (8,1,false,0), (13,0,true,0), (9,8,true,0), (10,9,false,0), (11,9,false,0), (12,9,false,0), (14,0,true,0), (7,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5833cd34e58f882a) (edge c4781a4657d72e7b6) c10c8ff9915134db4 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem caf55a1e6e89f6af3 : Universal (edge c73299d2396a56332) 15 :=
  combine_pieces c73299d2396a56332 ccc14f942540ae23b cfa37313da80b2958 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    10 9 (by exact @c31869f6022307aad) (by exact @c0950f176780bb2c0) (by decide) (by decide)

theorem cc3b77eff1a3c6214 : PortOrder.Middle (edge cb0d6459fdaad2512) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb0d6459fdaad2512) c089e079d809f460f 29 12 15 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (12,0,false,0), (8,7,true,0), (13,12,false,0), (14,12,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (15,12,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb0d6459fdaad2512) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c281d81cfc30d2e6e : Universal (edge c841f69f73b35c582) 17 :=
  combine_pieces c841f69f73b35c582 ccc14f942540ae23b cd26479f091f151f0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    10 11 (by exact @c31869f6022307aad) (by exact @c2a0fe8097710f5bb) (by decide) (by decide)

theorem ce67489b542abb6fa : PortOrder.Middle (edge c58ae9fab723a4f9f) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c58ae9fab723a4f9f) cf8893fdf69daad6d 18 8 9 {2}
    [(1,2,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c58ae9fab723a4f9f) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cda37a68c36a22fee : Universal (edge c50ed22ffa8351598) 10 :=
  combine_pieces c50ed22ffa8351598 c3dcd9d8a3997b537 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 3 (by exact @cef15c49437f331d7) (by exact @c23283b870e88006f) (by decide) (by decide)

def c0fe3de7efda5ac0e : Rule (edge c58ae9fab723a4f9f) :=
  labelled_rule c58ae9fab723a4f9f c4781a4657d72e7b6 cacca419642a5e68c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @c9dce2a970873a9f6) (by decide) (by decide)

theorem cc81c1b4cf5106eca : PortOrder.Middle (edge c009fc292f86cd94e) 15 6 7 := by
  intro R ht deg
  apply ScoreSeed.run (edge c009fc292f86cd94e) c3d7d4dbb0cf0deaf 15 6 7 {6}
    [(0,6,true,0), (7,6,false,0), (8,6,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (9,6,false,0), (5,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c009fc292f86cd94e) (edge c4781a4657d72e7b6) c3d7d4dbb0cf0deaf {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 7 7 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c3e6f8a401808bff5 : Rule (edge c009fc292f86cd94e) :=
  labelled_rule c009fc292f86cd94e c4781a4657d72e7b6 c51a3acbbfe495b08 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c035e804de7a8a7c9) (by decide) (by decide)

def c791b135407cb34c2 : Rule (edge c6dd76524eb32cb77) :=
  labelled_rule c6dd76524eb32cb77 c4781a4657d72e7b6 cd08adc3731cba15e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @c60586e8e0acb467a) (by decide) (by decide)

def c4ec76a27c106a51a : Rule (edge c6dd76524eb32cb77) :=
  labelled_rule c6dd76524eb32cb77 c333a878e83ea8d96 c33c3500cd4fda069 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c330bc95f390e778f) (by decide) (by decide)

def cf7e23be90d4dd13b : Rule (edge c009fc292f86cd94e) :=
  labelled_rule c009fc292f86cd94e c333a878e83ea8d96 cb0aa7ad72a220112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c6464bd309f979600) (by decide) (by decide)

def c542f33d4ff002905 : Rule (edge c58ae9fab723a4f9f) :=
  labelled_rule c58ae9fab723a4f9f c333a878e83ea8d96 c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cbab43efa971201d3) (by decide) (by decide)

theorem c25c5978771397392 : PortOrder.Middle (edge c92a6c00c7ea897e9) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c92a6c00c7ea897e9) c867746e526138f54 31 13 18 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,12,true,0), (6,1,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c92a6c00c7ea897e9) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5a05421e5ab8cde1 : Universal (edge c0d6a81e2b5e7d320) 19 :=
  combine_pieces c0d6a81e2b5e7d320 ccc14f942540ae23b c806c62663f225da8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    10 13 (by exact @c31869f6022307aad) (by exact @c24a43152775a63cf) (by decide) (by decide)

theorem c080395a6ffc1f382 : PortOrder.Middle (edge c99dc6abe2628af2e) 19 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c99dc6abe2628af2e) c43ca21eb6b2d4785 19 8 9 {7}
    [(0,7,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (1,0,false,0), (2,1,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,7,false,0), (6,1,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c99dc6abe2628af2e) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c649a87e95036352e : Rule (edge c99dc6abe2628af2e) :=
  labelled_rule c99dc6abe2628af2e c6e4e53caf045bddd c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c46340451778c0918) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccd94c57ad5892655 : Rule (edge c99dc6abe2628af2e) :=
  labelled_rule c99dc6abe2628af2e c4038fb9b25c265fd c6c2f0f8fdbab302b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @cbab43efa971201d3) (by decide) (by decide)

def c5faf3ec8de95c4db : Rule (edge c70410c251e0f8a57) :=
  labelled_rule c70410c251e0f8a57 c4038fb9b25c265fd cb0aa7ad72a220112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c6464bd309f979600) (by decide) (by decide)

def ce40027d4d982cce6 : Rule (edge cd2543bbdfa5dc7cf) :=
  labelled_rule cd2543bbdfa5dc7cf c4038fb9b25c265fd c33c3500cd4fda069 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c330bc95f390e778f) (by decide) (by decide)

def cc5f04d914aeb7049 : Rule (edge cd2543bbdfa5dc7cf) :=
  labelled_rule cd2543bbdfa5dc7cf c4781a4657d72e7b6 c3be75ff17527eed1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c3629954699ba29db) (by decide) (by decide)

theorem cbf130371b6ddd031 : PortOrder.Middle (edge c96c60b3fbf253743) 33 13 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c96c60b3fbf253743) c4ebe8a20e51268a3 33 13 19 {12}
    [(0,12,false,0), (13,12,true,0), (14,12,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (15,12,true,0), (6,1,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c96c60b3fbf253743) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

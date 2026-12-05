import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer01x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c742f425e08cb7261 : Rule (edge c7d12a2d41ecffa9f) :=
  labelled_rule c7d12a2d41ecffa9f ca62d18ca48b3dfa8 c86bb33dab8baff29 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    4 12 (by exact @c0438b30a0b68fe7b) (by exact @c4b155e78f6196097) (by decide) (by decide)

def c1f07662ef4002f49 : Rule (edge c499aeb685a75b23e) :=
  labelled_rule c499aeb685a75b23e ca62d18ca48b3dfa8 cf34391213d6840c6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    4 10 (by exact @c0438b30a0b68fe7b) (by exact @c93df4c9e5a025ed9) (by decide) (by decide)

def cea3565c701f5e18b : Rule (edge cd52af4cdd91460e6) :=
  labelled_rule cd52af4cdd91460e6 ca62d18ca48b3dfa8 c8161519fb1a4dc47 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    4 8 (by exact @c0438b30a0b68fe7b) (by exact @c2870cd3f581f41ac) (by decide) (by decide)

theorem c981f760620d9d5f2 : PortOrder.Middle (edge c607a884cafc2fb48) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c607a884cafc2fb48) c43ca21eb6b2d4785 18 8 9 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (10,7,true,0), (11,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c607a884cafc2fb48) (edge c4781a4657d72e7b6) c43ca21eb6b2d4785 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cccbaa2a68941a61f : Rule (edge c607a884cafc2fb48) :=
  labelled_rule c607a884cafc2fb48 cca39cb3def80db1c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @c1392da4d42cb48ec) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccdbdeed1a8f30c52 : Rule (edge c607a884cafc2fb48) :=
  labelled_rule c607a884cafc2fb48 c4038fb9b25c265fd c3ff6f20edbdc4c73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c593b3c80f7d010a7) (by decide) (by decide)

def ce21d48472fd02acf : Rule (edge c031fa773b544c249) :=
  labelled_rule c031fa773b544c249 c23c160a343dda29e c3ff6f20edbdc4c73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c593b3c80f7d010a7) (by decide) (by decide)

theorem c003b962b4c24ec72 : Universal (edge c4ef52e51f5de6404) 16 :=
  combine_pieces c4ef52e51f5de6404 c34c48e5c53b21761 cb369f3a5b060e1a2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    11 9 (by exact @c4ce36e91b7f556f8) (by exact @c4728d7666d542efb) (by decide) (by decide)

theorem c497ee50630a336c3 : PortOrder.Middle (edge cddfaa4c025573be2) 28 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cddfaa4c025573be2) c255c4730e1c4c3da 28 12 14 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,true,0), (12,0,false,0), (2,1,false,0), (13,12,false,0), (14,12,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (16,8,true,0), (15,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cddfaa4c025573be2) (edge c4781a4657d72e7b6) c255c4730e1c4c3da {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6d0c331c57fdaa14 : PortOrder.Middle (edge c9600e77c83bb3bb4) 26 12 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9600e77c83bb3bb4) c06f69c59ecee886b 26 12 14 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (11,0,false,0), (2,1,false,0), (12,11,false,0), (13,11,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (10,7,true,0), (15,7,true,0), (14,7,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9600e77c83bb3bb4) (edge c4781a4657d72e7b6) c06f69c59ecee886b {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c627ebdf5f12af119 : Universal (edge c5b8da2a8d3764f40) 15 :=
  combine_pieces c5b8da2a8d3764f40 c27f045482b4c24b2 cb369f3a5b060e1a2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    9 9 (by exact @c76806c73759d4979) (by exact @c4728d7666d542efb) (by decide) (by decide)

def c8172339278be963d : Rule (edge ce1b93ec524cd37e3) :=
  labelled_rule ce1b93ec524cd37e3 c765d14f5f324bcfd c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @c1463c3f58544d1c3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce761f397d5d91ca6 : PortOrder.Middle (edge cbfe325657016cc90) 22 10 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbfe325657016cc90) c8fc3f9ad8c71adab 22 10 11 {8}
    [(0,8,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (1,0,true,0), (2,1,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (6,2,false,0), (7,2,false,0), (13,8,true,0), (12,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbfe325657016cc90) (edge c4781a4657d72e7b6) c8fc3f9ad8c71adab {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c60530594dc3b2608 : Universal (edge c1cf5b1ec8ad8fc58) 12 :=
  LeafCertificates.relabel c1cf5b1ec8ad8fc58 ca3f1085d8f1fb053 ([1, 0, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @cc9c127fc02313018) (by decide)

def c06797fd783b6c865 : Rule (edge cbfe325657016cc90) :=
  labelled_rule cbfe325657016cc90 c23c160a343dda29e c4569a35b38c57727 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c4e72d0e821e69696) (by decide) (by decide)

theorem s6cap (r t : ℕ) : s6cost r t≤1 := by
  have core : s6coreCost t≤0 := by unfold s6coreCost; omega
  by_cases enough : 4≤r+2*t+1
  · have fallback : max (s6coreCost t) (4-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s6cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
    have ht : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> decide

theorem s7cap (r t : ℕ) : s7cost r t≤1 := by
  have core : s7coreCost t≤0 := by unfold s7coreCost; omega
  by_cases enough : 3≤r+2*t+1
  · have fallback : max (s7coreCost t) (3-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s7cost
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    refine pick _ _ _ (by decide) ?_
    exact fallback
  · have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    have ht : t=0 ∨ t=1 := by omega
    rcases hr with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem c3bd25ea0f722963d : Universal (edge c4e3428bba522ac19) 13 :=
  combine_pieces c4e3428bba522ac19 c34c48e5c53b21761 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 6 (by exact @c4ce36e91b7f556f8) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c30c955812092c1cd : Rule (edge cb5e1a7131de6701f) :=
  labelled_rule cb5e1a7131de6701f c23c160a343dda29e c251688b601cfb0ee ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c353ffd9bbcddf76e) (by decide) (by decide)

theorem c39ccc2d4561b92e2 : Universal (edge cc776aedf8fb66b88) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cc776aedf8fb66b88) 24 _ R ht size
  intro U _ R ht size
  exact c368fe464614507b7.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cae55055afb70aede : Universal (edge c61cbc5efe7748c63) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c61cbc5efe7748c63) 26 _ R ht size
  intro U _ R ht size
  exact cfc9d26f3d7d29463.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c4a75a99446309ffa : Universal (edge cfdf9afd738369538) 11 :=
  combine_pieces cfdf9afd738369538 c34c48e5c53b21761 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    11 4 (by exact @c4ce36e91b7f556f8) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c9badb93ec8578a0e : Rule (edge c927cb0b667b04fdf) :=
  labelled_rule c927cb0b667b04fdf c318e866e782d32cc cb8d16447b723eac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @cdc2b1b079392c4a9) (by exact @cae12e36ce15d499c) (by decide) (by decide)

def ccac12d5d3f8d8a89 : Rule (edge c978c80bfdc313875) :=
  labelled_rule c978c80bfdc313875 cf6e31052a120d75e c51c45282374beb27 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1]).get
    2 3 (by exact @c7a9b827b73cf5980) (by exact @c580156023af2ad70) (by decide) (by decide)

def c4e7466317b11de70 : Rule (edge c978c80bfdc313875) :=
  labelled_rule c978c80bfdc313875 c4781a4657d72e7b6 cb8d16447b723eac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0]).get
    1 4 (by exact @cd06fbaed28e3fe49) (by exact @cae12e36ce15d499c) (by decide) (by decide)

def cf0bbddbe7fe07bd4 : Rule (edge c978c80bfdc313875) :=
  labelled_rule c978c80bfdc313875 c506505ea77394bb5 c78b4206075b260d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ())]).get
    0 5 (by exact @c7227043c9b76d235) (by exact @c292a4169010ea257) (by decide) (by decide)

def c1e21b60ac75be4fa : Rule (edge c39afaebc3999e4c2) :=
  labelled_rule c39afaebc3999e4c2 c23c160a343dda29e cb8d16447b723eac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3)]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @cae12e36ce15d499c) (by decide) (by decide)

theorem c7b36f08c22f8bc0f : Universal (edge c46e304326494c8e2) 10 :=
  combine_pieces c46e304326494c8e2 c7517c4eb6b9365ab c2c774f5b319b9aa1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 1, .inr 2]).get
    10 4 (by exact @c33502228f278a7e3) (by exact @c4e2d5798643819f9) (by decide) (by decide)

theorem c6b3d5ae4b80dd313 : Universal (edge ced9016732b54980d) 11 :=
  combine_pieces ced9016732b54980d c34c48e5c53b21761 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    11 2 (by exact @c4ce36e91b7f556f8) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c1027694694e9be58 : Rule (edge c460e0f63b9e6fda4) :=
  labelled_rule c460e0f63b9e6fda4 c23c160a343dda29e c08f910c6c5d14686 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c8284aa92710aa318) (by decide) (by decide)

theorem c82bedba1b0220d26 : Universal (edge c524360e8adbea85e) 32 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c524360e8adbea85e) 32 _ R ht size
  intro U _ R ht size
  exact c719f73c673e4fc92.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c97fb5e6b429185df : Universal (edge c925f694523907915) 34 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c925f694523907915) 34 _ R ht size
  intro U _ R ht size
  exact c060f4f0d82fc544d.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb45e006870120d03 : Universal (edge c7117a70d9d2704e7) 13 :=
  combine_pieces c7117a70d9d2704e7 c96c41e37559dd2b6 c333a878e83ea8d96 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 3 (by exact @cbc9e560ed3051062) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4046d222ca9b02c5 : Rule (edge cae874f234992df7c) :=
  labelled_rule cae874f234992df7c c610b7f39ce6e06a1 cae44a7f27cdab4cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

def ccdd8561a9d53a57a : Rule (edge cae874f234992df7c) :=
  labelled_rule cae874f234992df7c c69d8d0d152c89ee5 c39922b1b82fd3bdd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @cc9f72d394a53c4be) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cf85ed8ab1408a4fc : Rule (edge c83ac70284df2525c) :=
  labelled_rule c83ac70284df2525c c8fc51f7eb37c7936 cae44a7f27cdab4cf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 8 (by exact @c9a42a21c55c730d0) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

def c79548fdcceee35fe : Rule (edge c83ac70284df2525c) :=
  labelled_rule c83ac70284df2525c c014a5221047c15a2 c39922b1b82fd3bdd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @cc8b27ec988f3f5f0) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem s8cap (r t : ℕ) : s8cost r t≤1 := by
  have core : s8coreCost t≤0 := by unfold s8coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s8coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s8cost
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

theorem cd4d07b2ecf49f0d8 : Universal (edge cff45595defe678a4) 12 :=
  combine_pieces cff45595defe678a4 c3e2c7fa60d5aaeb4 c17703e7aad2c957b ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c02414b844a09d3ac) (by decide) (by decide)

theorem c7a859c050ff8c2b6 : Universal (edge ca2d3676af074cf83) 13 :=
  combine_pieces ca2d3676af074cf83 c3e2c7fa60d5aaeb4 cf623f9a0f1e533e0 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @cf963b79ffd77d7be) (by decide) (by decide)

theorem c5441ab5031a13c12 : Universal (edge ce53dbd5099375142) 12 :=
  combine_pieces ce53dbd5099375142 c3e2c7fa60d5aaeb4 c5ec801b62eaa2014 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem caed3f8a6bd319c76 : Universal (edge c78d47a8e9917fd50) 12 :=
  combine_pieces c78d47a8e9917fd50 c3e2c7fa60d5aaeb4 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem cfa4b2bf83dd9b1f0 : Universal (edge cf56545ed6ee87023) 13 :=
  combine_pieces cf56545ed6ee87023 c7f26bb9220e70106 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c06d93ce66a1f9c2c : Universal (edge c506bd7a6b0ced382) 14 :=
  combine_pieces c506bd7a6b0ced382 c7517c4eb6b9365ab c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c799235c1e2af230a : Universal (edge c139d03ee0b4bca02) 15 :=
  combine_pieces c139d03ee0b4bca02 c69d8d0d152c89ee5 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c6b85abaf7c865ac2 : Universal (edge cbfb9dc90a76091e0) 16 :=
  combine_pieces cbfb9dc90a76091e0 c014a5221047c15a2 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @cc8b27ec988f3f5f0) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem ccdb0585be39a4033 : Universal (edge c3fbf778d0786516b) 13 :=
  combine_pieces c3fbf778d0786516b c3e2c7fa60d5aaeb4 c0380afbdfa76d05b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @c39e3a72c41d0dabe) (by decide) (by decide)

theorem cc2f186eb0857f0dc : Universal (edge c7e8b5f5cbbb3148d) 14 :=
  combine_pieces c7e8b5f5cbbb3148d ca282e1e1c9e3dbd2 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem cb54159f35f6695aa : Universal (edge cf2b4fe7c17995d1b) 15 :=
  combine_pieces cf2b4fe7c17995d1b c7ee418bb889beef0 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c05fe8e95d4cba7b2 : Universal (edge c00e124c23d3aefd5) 16 :=
  combine_pieces c00e124c23d3aefd5 c7f27ef9b1f26ba5f c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c5386fa7250073d7f) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem cb58abc78f39d7ae5 : Universal (edge c66bc1ddcd9559a2e) 14 :=
  combine_pieces c66bc1ddcd9559a2e c52f71ffa3a6dcd08 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c26db5f3ed9c1dfc7 : Universal (edge c0e21b24fc48c7e65) 15 :=
  combine_pieces c0e21b24fc48c7e65 c2be4a491bcf37cda c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem cc7087287e2ebc48c : Universal (edge cbb02f718d7f1809b) 16 :=
  combine_pieces cbb02f718d7f1809b c0b149af1820c471a c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cf7b5129eaf284fbc) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem c621dab49bddb5cfe : Universal (edge cbb51183791921b3c) 15 :=
  combine_pieces cbb51183791921b3c cdc02e8a138f99634 c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca56b91a581e8b1a1) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem s9cap (r t : ℕ) : s9cost r t≤0 := by
  have core : s9coreCost t≤0 := by unfold s9coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s9coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s9cost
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

theorem cd8b768da1c6c4bb5 : PortOrder.Middle (edge ca35a5e3ba66b7f56) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca35a5e3ba66b7f56) c5bb2f33c17589062 20 9 11 {6}
    [(1,6,false,0), (7,6,true,0), (0,1,true,0), (2,1,true,0), (10,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca35a5e3ba66b7f56) (edge c4781a4657d72e7b6) c5bb2f33c17589062 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf1277f59bdf38bbf : Universal (edge c5b2427cc007e3941) 12 :=
  combine_pieces c5b2427cc007e3941 c3e2c7fa60d5aaeb4 c78f0d1ed3a1fbb59 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @cc24335743d01cc5a) (by decide) (by decide)

theorem cdcea6d2eac607086 : Universal (edge caa4a918809db4dc3) 13 :=
  combine_pieces caa4a918809db4dc3 c3e2c7fa60d5aaeb4 c65214964dfdb7687 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @c2e140338816efce3) (by decide) (by decide)

theorem c6bce324a84cd929f : Universal (edge c27f5d0888828a199) 12 :=
  combine_pieces c27f5d0888828a199 c39922b1b82fd3bdd cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem ce7cb31f3a37bc9d1 : Universal (edge cb05ad0c67a07c176) 13 :=
  combine_pieces cb05ad0c67a07c176 c7f26bb9220e70106 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem c690dce94fdcf599e : Universal (edge c343530a9fa0d6937) 14 :=
  combine_pieces c343530a9fa0d6937 c7517c4eb6b9365ab cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem ce2468cc58c322171 : Universal (edge c2cafa5c2707eb2bb) 15 :=
  combine_pieces c2cafa5c2707eb2bb c69d8d0d152c89ee5 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem c7d7dc2af7230a590 : Universal (edge c5d50a88e93b6b2cd) 16 :=
  combine_pieces c5d50a88e93b6b2cd c014a5221047c15a2 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @cc8b27ec988f3f5f0) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem c1108e7ff2f849037 : Universal (edge cc9918a81ea163407) 13 :=
  combine_pieces cc9918a81ea163407 cab09b8411fb99fe2 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem ce2c3791a3666591a : Universal (edge c31e4c9a5122f5eeb) 14 :=
  combine_pieces c31e4c9a5122f5eeb ca282e1e1c9e3dbd2 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @c75568acade2a4d89) (by decide) (by decide)

theorem c08ceb1db493ed678 : Universal (edge c99764c077985db3a) 15 :=
  combine_pieces c99764c077985db3a c7ee418bb889beef0 cb49d132a9931a46f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @c75568acade2a4d89) (by decide) (by decide)

noncomputable def cd0c3dc5bc52af554 : PortOrder.Rule (edge ce3d354c138ba9da7) :=
  PortOrder.labelled ce3d354c138ba9da7 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd0288fc409a5796f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd0288fc409a5796f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf534aa52aab50423) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce3d354c138ba9da7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd0288fc409a5796f c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s10cap (r t : ℕ) : s10cost r t≤0 := by
  have core : s10coreCost t≤0 := by unfold s10coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s10coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s10cost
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

theorem s11cap (r t : ℕ) : s11cost r t≤0 := by
  have core : s11coreCost t≤0 := by unfold s11coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s11coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s11cost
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

theorem c260f04a4708402f7 : Universal (edge c0bbc4b8a69525a36) 14 :=
  combine_pieces c0bbc4b8a69525a36 c5f5b94c6e2d557f1 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1]).get
    14 2 (by exact @c50b7112508afef0b) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c83aaeb60d422fe0f : Universal (edge cc56f8ef0b1c529f5) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cc56f8ef0b1c529f5) 24 _ R ht size
  intro U _ R ht size
  exact c0ee6fc0c6312827e.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cf774a4360f9c5af8 : Universal (edge caaf55ca079350d21) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge caaf55ca079350d21) 26 _ R ht size
  intro U _ R ht size
  exact cdab99a13a184fe6a.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem ccb25e0c693205eb4 : Universal (edge c9bf4c81222ac0f5a) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c9bf4c81222ac0f5a) 30 _ R ht size
  intro U _ R ht size
  exact c8267cedf79cf87ad.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd65f9f2ecd2d69de : PortOrder.Middle (edge ce31b96a9c186d26b) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce31b96a9c186d26b) c8f78a10401722df6 31 11 16 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce31b96a9c186d26b) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c75d96f28450e140f : Universal (edge cc1476f686dd7b759) 16 :=
  combine_pieces cc1476f686dd7b759 c4bf2f3ef40ac2607 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9]).get
    16 2 (by exact @c0e1b88f2793975ff) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem ceae5da0d5ce7ce4b : PortOrder.Middle (edge c5fb3fe945c0a8f36) 25 11 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5fb3fe945c0a8f36) c90c01b0812823e5a 25 11 14 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (13,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5fb3fe945c0a8f36) (edge c4781a4657d72e7b6) c90c01b0812823e5a {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7c78b6f2f33db192 : Universal (edge c0ebc8da2b5a41e6c) 15 :=
  combine_pieces c0ebc8da2b5a41e6c c7f26bb9220e70106 c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def c2f8c66393c64a9fa : Rule (edge c809039c9b383bff1) :=
  labelled_rule c809039c9b383bff1 c4038fb9b25c265fd c5f5b94c6e2d557f1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @c50b7112508afef0b) (by decide) (by decide)

def c483ac8fea8a37c66 : Rule (edge c1bb1145945f7a8e8) :=
  labelled_rule c1bb1145945f7a8e8 c4038fb9b25c265fd c8a75f6f167b7ab45 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @ccd7b8f2d858ca805) (by decide) (by decide)

def c39827c35b8a94757 : Rule (edge cf4d6ea2db44ccdda) :=
  labelled_rule cf4d6ea2db44ccdda c4038fb9b25c265fd c3dcd9d8a3997b537 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @cef15c49437f331d7) (by decide) (by decide)

def cb6b513d545d69f8f : Rule (edge cbddc3424d26a0cc1) :=
  labelled_rule cbddc3424d26a0cc1 c4038fb9b25c265fd c9a676aa73f923719 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @c9410e44c447ca132) (by decide) (by decide)

def c6e9bc1975f600df6 : Rule (edge cbddc3424d26a0cc1) :=
  labelled_rule cbddc3424d26a0cc1 c318e866e782d32cc c32d1fb847da86d6d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c2927fd5cdbae10c0) (by decide) (by decide)

def cf60d9e7f73512fef : Rule (edge cbddc3424d26a0cc1) :=
  labelled_rule cbddc3424d26a0cc1 c4781a4657d72e7b6 cb2403b8154ec4618 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @cfc8adcdb4dbde551) (by decide) (by decide)

def c2605c7a1820d9829 : Rule (edge cf4d6ea2db44ccdda) :=
  labelled_rule cf4d6ea2db44ccdda c333a878e83ea8d96 c32d1fb847da86d6d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c2927fd5cdbae10c0) (by decide) (by decide)

def cd3a2edf5ca4f5072 : Rule (edge c809039c9b383bff1) :=
  labelled_rule c809039c9b383bff1 c333a878e83ea8d96 c4bf2f3ef40ac2607 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c0e1b88f2793975ff) (by decide) (by decide)

theorem c3550ed450874536d : PortOrder.Middle (edge c4781f37193377a90) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4781f37193377a90) ce1818aa41ecf3b9a 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4781f37193377a90) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c28326f911d65b3c0 : Rule (edge cdb988f8beddd5e25) :=
  labelled_rule cdb988f8beddd5e25 c23c160a343dda29e c5653410f4c615d03 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c1008fdc3adebcb2c : Rule (edge c349405e86a050fcc) :=
  labelled_rule c349405e86a050fcc c23c160a343dda29e c3f6352820471d48b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

def cd09fb2b21dbd6d7a : Rule (edge cdb988f8beddd5e25) :=
  labelled_rule cdb988f8beddd5e25 c333a878e83ea8d96 c34c48e5c53b21761 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem c7707bfb5df42ae90 : PortOrder.Middle (edge cbc097882b4dc9ee0) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbc097882b4dc9ee0) cb9809826c0cd0019 26 12 15 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (13,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbc097882b4dc9ee0) (edge c4781a4657d72e7b6) cb9809826c0cd0019 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c181bf6972470dbad : Universal (edge ce30968c120de709b) 16 :=
  combine_pieces ce30968c120de709b c7517c4eb6b9365ab c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def c4620977585ab6da3 : Rule (edge c9b69001e65db2319) :=
  labelled_rule c9b69001e65db2319 c23c160a343dda29e c5f5b94c6e2d557f1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c50b7112508afef0b) (by decide) (by decide)

def c0e0374536f9175d9 : Rule (edge c361008496fce562c) :=
  labelled_rule c361008496fce562c c23c160a343dda29e c8a75f6f167b7ab45 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @ccd7b8f2d858ca805) (by decide) (by decide)

def c29eeb60a1b5c2295 : Rule (edge cd245ad400ab06fbf) :=
  labelled_rule cd245ad400ab06fbf c23c160a343dda29e c8b9caf0444d8782c ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c6f96d1fcf7cc0a7b) (by decide) (by decide)

def c744ac47829c11cb7 : Rule (edge c2cd775c37af3ca67) :=
  labelled_rule c2cd775c37af3ca67 c23c160a343dda29e c9a676aa73f923719 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c9410e44c447ca132) (by decide) (by decide)

def c04575e7d267a0233 : Rule (edge c585c15bac3680d99) :=
  labelled_rule c585c15bac3680d99 c23c160a343dda29e ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4]).get
    5 3 (by exact @c3eac7d81e22cfc6b) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem c5b9f08abe4b100c2 : Universal (edge c529bb8597f8d5713) 10 :=
  combine_pieces c529bb8597f8d5713 c7517c4eb6b9365ab cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5]).get
    10 2 (by exact @c33502228f278a7e3) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c0748d6685479f09a : PortOrder.Middle (edge c84bf3899f1627d5f) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c84bf3899f1627d5f) c2d5a1d065baed4d5 35 15 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c84bf3899f1627d5f) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9860e7b43106b173 : Rule (edge c83ff3929a3dc0067) :=
  labelled_rule c83ff3929a3dc0067 c610b7f39ce6e06a1 c5653410f4c615d03 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5]).get
    6 7 (by exact @c3ce7e2d578d5b7e1) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c50663af6627dcc32 : Rule (edge c83ff3929a3dc0067) :=
  labelled_rule c83ff3929a3dc0067 c333a878e83ea8d96 c96c41e37559dd2b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @cbc9e560ed3051062) (by decide) (by decide)

def c1907841fbe1719e9 : Rule (edge c840680501d85e61d) :=
  labelled_rule c840680501d85e61d c610b7f39ce6e06a1 cb8d16447b723eac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @c3ce7e2d578d5b7e1) (by exact @cae12e36ce15d499c) (by decide) (by decide)

theorem cbb8f7a8fe653bd86 : Universal (edge cb87bc0e09dda1d57) 12 :=
  combine_pieces cb87bc0e09dda1d57 c69d8d0d152c89ee5 c2c774f5b319b9aa1 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @cc9f72d394a53c4be) (by exact @c4e2d5798643819f9) (by decide) (by decide)

def ccbdfb64805257d74 : Rule (edge cdb19de6beed30712) :=
  labelled_rule cdb19de6beed30712 c610b7f39ce6e06a1 c5f5b94c6e2d557f1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 14 (by exact @c3ce7e2d578d5b7e1) (by exact @c50b7112508afef0b) (by decide) (by decide)

def cd2f9e5fe6739c95b : Rule (edge c038e5862fd5ab00c) :=
  labelled_rule c038e5862fd5ab00c c610b7f39ce6e06a1 c8a75f6f167b7ab45 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @ccd7b8f2d858ca805) (by decide) (by decide)

def c9eddc1e74666972a : Rule (edge cea625ee6940a3e86) :=
  labelled_rule cea625ee6940a3e86 c610b7f39ce6e06a1 c3f6352820471d48b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem c0e7fcd90ae16d3a1 : PortOrder.Middle (edge c7ae2720ced3be01f) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7ae2720ced3be01f) c8f78a10401722df6 31 11 16 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7ae2720ced3be01f) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0ca0d42f2ac1607f : PortOrder.Middle (edge cd8b88f5093ac0514) 23 9 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd8b88f5093ac0514) c3d386884964a1d13 23 9 14 {1}
    [(0,1,false,0), (13,1,false,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd8b88f5093ac0514) (edge c4781a4657d72e7b6) c3d386884964a1d13 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c315f0fbf89618051 : Universal (edge cae4f4937a4c9026d) 15 :=
  combine_pieces cae4f4937a4c9026d cab09b8411fb99fe2 c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    7 10 (by exact @c30a81c0e10b8ef08) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

theorem ca47d92ed1f911c95 : Universal (edge c6fba1069c4ec1dd6) 14 :=
  combine_pieces c6fba1069c4ec1dd6 c5f5b94c6e2d557f1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    14 1 (by exact @c50b7112508afef0b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c322d2151a908abb9 : PortOrder.Middle (edge cc7c9415ff3918964) 20 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc7c9415ff3918964) c8c14a293455a07cb 20 9 12 {1}
    [(0,1,false,0), (2,1,true,0), (12,1,false,0), (5,0,true,0), (8,0,true,0), (6,5,true,0), (7,5,true,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc7c9415ff3918964) (edge c4781a4657d72e7b6) c8c14a293455a07cb {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca61db4c829951a05 : Universal (edge c8b00912fd05a124a) 11 :=
  combine_pieces c8b00912fd05a124a c8a75f6f167b7ab45 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    11 1 (by exact @ccd7b8f2d858ca805) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cd87f35df5413c4ea : Universal (edge c6a27f08c53af7109) 9 :=
  combine_pieces c6a27f08c53af7109 c3dcd9d8a3997b537 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @cef15c49437f331d7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c8c2a47424511baef : Universal (edge c69acc07597788da3) 7 :=
  combine_pieces c69acc07597788da3 c9a676aa73f923719 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0]).get
    7 1 (by exact @c9410e44c447ca132) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cc1bc898a4ffecfe1 : Rule (edge ca8d86b780cd73e3d) :=
  labelled_rule ca8d86b780cd73e3d c4781a4657d72e7b6 c2edfeda8be4a855d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c21583b3dcab2de08) (by decide) (by decide)

def c6f14d0d6230566a0 : Rule (edge ca8d86b780cd73e3d) :=
  labelled_rule ca8d86b780cd73e3d c318e866e782d32cc c90973f2a55248060 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7)]).get
    2 11 (by exact @cdc2b1b079392c4a9) (by exact @c8973c2a66539cf77) (by decide) (by decide)

def c1f9a4b51ef2d176f : Rule (edge c2d130bf4ea88cfed) :=
  labelled_rule c2d130bf4ea88cfed c333a878e83ea8d96 ca5d6bb71c98a3190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @cbedee8a6c28e5492) (by decide) (by decide)

def c78b573a2d392bae4 : Rule (edge c2d130bf4ea88cfed) :=
  labelled_rule c2d130bf4ea88cfed c506505ea77394bb5 c25ceaa8fb88a1662 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cd0ada93ae29a63b3) (by decide) (by decide)

theorem cd0451d7481144738 : PortOrder.Middle (edge c6ed99fcd140ab177) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6ed99fcd140ab177) ce1818aa41ecf3b9a 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (5,2,true,0), (17,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6ed99fcd140ab177) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1ba2f857059c3986 : PortOrder.Middle (edge c621548080a74eace) 25 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c621548080a74eace) c1ebb07c814d0a92d 25 11 15 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (13,1,false,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (4,1,true,0), (14,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c621548080a74eace) (edge c4781a4657d72e7b6) c1ebb07c814d0a92d {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce49c49061286595e : Universal (edge c978b27b426afd45d) 16 :=
  combine_pieces c978b27b426afd45d ca282e1e1c9e3dbd2 c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 10 (by exact @cc5ecbedd8b054a9b) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def c9801f8bf0169d9c6 : Rule (edge c905f27c27605b867) :=
  labelled_rule c905f27c27605b867 c4038fb9b25c265fd ca5d6bb71c98a3190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @cbedee8a6c28e5492) (by decide) (by decide)

def ce2a5de2f4bacd40e : Rule (edge c905f27c27605b867) :=
  labelled_rule c905f27c27605b867 c333a878e83ea8d96 c16c79a23bb67a484 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem c67f3df6664daf522 : PortOrder.Middle (edge cf8b7e18c20df8754) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8b7e18c20df8754) c2d5a1d065baed4d5 35 15 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (14,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (12,10,true,0), (15,14,true,0), (13,10,true,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8b7e18c20df8754) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfd36418f8519df7c : PortOrder.Middle (edge c5e8627822458e61f) 26 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5e8627822458e61f) cff4fb9938131ae00 26 12 16 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (13,1,false,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (14,1,true,0), (15,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5e8627822458e61f) (edge c4781a4657d72e7b6) cff4fb9938131ae00 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd620ff36d2931dbc : Universal (edge c6b07fa49339657a6) 17 :=
  combine_pieces c6b07fa49339657a6 c7ee418bb889beef0 c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 10 (by exact @cb03968306f208b9c) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def c1cdd55ec4d799731 : Rule (edge cf69b0f820ea9885f) :=
  labelled_rule cf69b0f820ea9885f c23c160a343dda29e ca5d6bb71c98a3190 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @cbedee8a6c28e5492) (by decide) (by decide)

def cd85cf095898e1209 : Rule (edge cf69b0f820ea9885f) :=
  labelled_rule cf69b0f820ea9885f c333a878e83ea8d96 c1e9a23e9944f1979 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @cc1895bc35dc55235) (by decide) (by decide)

theorem c0856f526a5d2d6b5 : Universal (edge c6553416062e0a63b) 10 :=
  combine_pieces c6553416062e0a63b c8b9caf0444d8782c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    10 1 (by exact @c6f96d1fcf7cc0a7b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c8b0162f772a8dd80 : Rule (edge c4a06acd45ac1343c) :=
  labelled_rule c4a06acd45ac1343c c23c160a343dda29e c7a683a3c729b1e65 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c9313e14dfd47b9ef) (by decide) (by decide)

theorem cfd704ad9676ef86a : Universal (edge c7a22703560b97a4c) 12 :=
  combine_pieces c7a22703560b97a4c c7ee418bb889beef0 c12674a1aca7e2807 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 4, .inl 5, .inl 6]).get
    11 5 (by exact @cb03968306f208b9c) (by exact @c214734bfa773a838) (by decide) (by decide)

theorem c064d20a542de954d : PortOrder.Middle (edge c903b76d1f870c392) 24 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c903b76d1f870c392) c1ebb07c814d0a92d 24 10 15 {1}
    [(0,1,false,0), (13,1,false,0), (14,1,false,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (10,9,true,0), (11,9,true,0), (12,9,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c903b76d1f870c392) (edge c4781a4657d72e7b6) c1ebb07c814d0a92d {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c578b8d49b420e9bf : Universal (edge c439aa6bdc946a6d7) 16 :=
  combine_pieces c439aa6bdc946a6d7 c52f71ffa3a6dcd08 c920c1ae73cb5d2dc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    9 10 (by exact @cbfca1ddaeeb0cd98) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def c2b27fbc38cd712d1 : Rule (edge caf87662ee7cf6ddd) :=
  labelled_rule caf87662ee7cf6ddd c333a878e83ea8d96 c18b1a77fe1e9baad ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c15cc085b83a9ad78) (by decide) (by decide)

def c0c80ecd9be4289f5 : Rule (edge caf87662ee7cf6ddd) :=
  labelled_rule caf87662ee7cf6ddd c506505ea77394bb5 c7cde806b27370839 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c514cbd63d2749ca9) (by decide) (by decide)

theorem s12cap (r t : ℕ) : s12cost r t≤1 := by
  have core : s12coreCost t≤0 := by unfold s12coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s12coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s12cost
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

theorem s13cap (r t : ℕ) : s13cost r t≤1 := by
  have core : s13coreCost t≤0 := by unfold s13coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s13coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s13cost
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

theorem s14cap (r t : ℕ) : s14cost r t≤1 := by
  have core : s14coreCost t≤0 := by unfold s14coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s14coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s14cost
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

noncomputable def c3db2e18f4a22d8fa : PortOrder.Rule (edge c1c3430e0d6e6d3a9) :=
  PortOrder.labelled c1c3430e0d6e6d3a9 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5bb7a1ac48fa0d81 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5bb7a1ac48fa0d81 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9b4cb4166ffea7ec) (by exact @c7227043c9b76d235))
    cb8ef870f1b1de053 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1c3430e0d6e6d3a9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5bb7a1ac48fa0d81 c506505ea77394bb5) p)) (cb8ef870f1b1de053 e.1) (cb8ef870f1b1de053 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c6e5944b8e7c40df7 : Universal (edge c5eae2b08ab6c43da) 12 :=
  combine_pieces c5eae2b08ab6c43da c3e2c7fa60d5aaeb4 c4288286971b258ac ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @c298219fddce255d8) (by decide) (by decide)

theorem c6c1660ded6b9a9bf : Universal (edge c62611521a2e03098) 13 :=
  combine_pieces c62611521a2e03098 c3e2c7fa60d5aaeb4 c9466b802b6cec4b8 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @c146dc940865ff111) (by decide) (by decide)

theorem cd845e86cda0eaea9 : Universal (edge c875f1e58602ed998) 13 :=
  combine_pieces c875f1e58602ed998 c7f26bb9220e70106 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem cb98698b572a81ff6 : Universal (edge cd6d05cbfb9e94ac4) 14 :=
  combine_pieces cd6d05cbfb9e94ac4 c7517c4eb6b9365ab c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c6711c352c8efe93d : Universal (edge c12e082247e662f4b) 15 :=
  combine_pieces c12e082247e662f4b c69d8d0d152c89ee5 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem cc079161383afedbe : Universal (edge c4b10e91dadccae49) 16 :=
  combine_pieces c4b10e91dadccae49 c014a5221047c15a2 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @cc8b27ec988f3f5f0) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem cb749a47362d6dd38 : Universal (edge c4ad0abe317c70f7b) 13 :=
  combine_pieces c4ad0abe317c70f7b c3e2c7fa60d5aaeb4 cb47ac83b6a4119e2 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    6 9 (by exact @c446cc96bbc4b7064) (by exact @c3ee922a66053eb1d) (by decide) (by decide)

theorem cf5ead38d9358485f : Universal (edge c3e6487ef4db59851) 14 :=
  combine_pieces c3e6487ef4db59851 ca282e1e1c9e3dbd2 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c1b4b7de897a987d4 : Universal (edge c8932e7373d7e02fc) 15 :=
  combine_pieces c8932e7373d7e02fc c7ee418bb889beef0 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c0c45c1b467b1b87e : Universal (edge cc9f46d9c48448070) 16 :=
  combine_pieces cc9f46d9c48448070 c7f27ef9b1f26ba5f c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c5386fa7250073d7f) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c8ea35e0a7df8af21 : Universal (edge ceeed238d9d1b0881) 14 :=
  combine_pieces ceeed238d9d1b0881 c52f71ffa3a6dcd08 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c63d8278837271dfa : Universal (edge cceedb13ec03da896) 15 :=
  combine_pieces cceedb13ec03da896 c2be4a491bcf37cda c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem cbc8504fcaa836f39 : Universal (edge c40f69b94a6c6a7ae) 16 :=
  combine_pieces c40f69b94a6c6a7ae c0b149af1820c471a c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cf7b5129eaf284fbc) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem c8b08b115381bc6c0 : Universal (edge c2427908969e8320f) 15 :=
  combine_pieces c2427908969e8320f cdc02e8a138f99634 c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca56b91a581e8b1a1) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem s15cap (r t : ℕ) : s15cost r t≤0 := by
  have core : s15coreCost t≤0 := by unfold s15coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s15coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s15cost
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

theorem c8cb4cd31745155f6 : PortOrder.Middle (edge c2b85266c4de0420a) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2b85266c4de0420a) c5bb2f33c17589062 20 9 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (10,0,true,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (11,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2b85266c4de0420a) (edge c4781a4657d72e7b6) c5bb2f33c17589062 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cda6262c3ac0b9a77 : Universal (edge c6e2caeb0514de694) 11 :=
  combine_pieces c6e2caeb0514de694 ce44a9215c2b05301 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @cb3cd95fc16a18f86) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cd20593a2f49febab : Universal (edge cc80884b839208b56) 13 :=
  combine_pieces cc80884b839208b56 c7f26bb9220e70106 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem cd3dd95aa256ca23e : Universal (edge c67996fa3f11938e2) 14 :=
  combine_pieces c67996fa3f11938e2 c7517c4eb6b9365ab c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    10 8 (by exact @c33502228f278a7e3) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem c494aab20d17c5f9e : Universal (edge c85b7e23e6b1ee20c) 15 :=
  combine_pieces c85b7e23e6b1ee20c c69d8d0d152c89ee5 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    12 8 (by exact @cc9f72d394a53c4be) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem caec16810081ec79d : Universal (edge c44b6896ff7a97ea0) 16 :=
  combine_pieces c44b6896ff7a97ea0 c014a5221047c15a2 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @cc8b27ec988f3f5f0) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem c089949a5063fd581 : Universal (edge ccc1eb71d24391c82) 13 :=
  combine_pieces ccc1eb71d24391c82 cab09b8411fb99fe2 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem cf9be8ef999b106d5 : Universal (edge c60810a297eaa9d92) 14 :=
  combine_pieces c60810a297eaa9d92 ca282e1e1c9e3dbd2 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cc5ecbedd8b054a9b) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem c0865dcfedc9ab2e4 : Universal (edge c9998848295fa9af8) 15 :=
  combine_pieces c9998848295fa9af8 c7ee418bb889beef0 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @cb03968306f208b9c) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem cbd66d3d5a88c299d : Universal (edge cc49a469a2f371ed5) 14 :=
  combine_pieces cc49a469a2f371ed5 c52f71ffa3a6dcd08 c598d9f384a19b30b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5]).get
    9 8 (by exact @cbfca1ddaeeb0cd98) (by exact @cc2a21378218c56a6) (by decide) (by decide)

theorem s16cap (r t : ℕ) : s16cost r t≤0 := by
  have core : s16coreCost t≤0 := by unfold s16coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s16coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s16cost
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

theorem s17cap (r t : ℕ) : s17cost r t≤0 := by
  have core : s17coreCost t≤0 := by unfold s17coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s17coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s17cost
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

theorem c959c07bdb7751dc9 : Universal (edge c5328d561eb473d86) 16 :=
  combine_pieces c5328d561eb473d86 c7f27ef9b1f26ba5f ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c5386fa7250073d7f) (by exact @c95041e7cf40f304b) (by decide) (by decide)

theorem c3d9dd5d49e08c3fc : Universal (edge c13431cfcb89f9d74) 15 :=
  combine_pieces c13431cfcb89f9d74 c2be4a491bcf37cda ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c95041e7cf40f304b) (by decide) (by decide)

theorem c53d5390b4b5de280 : Universal (edge c5824973d0664d3d8) 16 :=
  combine_pieces c5824973d0664d3d8 c0b149af1820c471a ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @cf7b5129eaf284fbc) (by exact @c95041e7cf40f304b) (by decide) (by decide)

theorem s18cap (r t : ℕ) : s18cost r t≤0 := by
  have core : s18coreCost t≤0 := by unfold s18coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s18coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s18cost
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

theorem c1aa9c0068e7e668d : PortOrder.Middle (edge ce34753610e93df15) 21 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce34753610e93df15) c5bb2f33c17589062 21 8 11 {6}
    [(1,6,false,0), (0,1,true,0), (2,1,true,0), (9,0,false,0), (3,2,false,0), (4,2,false,0), (10,9,true,0), (11,9,true,0), (5,2,false,0), (7,6,true,0), (8,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce34753610e93df15) (edge c4781a4657d72e7b6) c5bb2f33c17589062 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c07d9a24f75368cd2 : PortOrder.Middle (edge c9f1879454bdb92f5) 13 5 6 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9f1879454bdb92f5) c1f33af3e7ee75dd4 13 5 6 {1}
    [(0,1,true,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,false,0), (6,5,false,0), (7,5,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9f1879454bdb92f5) (edge c4781a4657d72e7b6) c1f33af3e7ee75dd4 {1} ([0, 0, 0, 0, 0, 0, 0, 0]).get
    1 6 6 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c78bd445e4451d162 : Rule (edge c9f1879454bdb92f5) :=
  labelled_rule c9f1879454bdb92f5 c506505ea77394bb5 c4c145195bcb2a1f4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c3bd2ac33e19fe270) (by decide) (by decide)

def c1e58ca0f5af6aa45 : Rule (edge c9f1879454bdb92f5) :=
  labelled_rule c9f1879454bdb92f5 cfbcd619aa2038195 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @ce43af925b9eda8ad) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cae2241eb437b4492 : Universal (edge c72ef18244b40c45a) 16 :=
  combine_pieces c72ef18244b40c45a c7f27ef9b1f26ba5f c9196becda0bf7b74 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c5386fa7250073d7f) (by exact @c1c1ff65b5013cb1a) (by decide) (by decide)

noncomputable def c4a46993aadd56b97 : PortOrder.Rule (edge c2231c2118939a7f1) :=
  PortOrder.labelled c2231c2118939a7f1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7fe05593247a6177 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7fe05593247a6177 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5daa1628faa96bdc) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2231c2118939a7f1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7fe05593247a6177 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cacf84c17cdf945f4 : Universal (edge cd357806a88ebc508) 15 :=
  combine_pieces cd357806a88ebc508 c2be4a491bcf37cda c9196becda0bf7b74 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @c3c9adf61a4170915) (by exact @c1c1ff65b5013cb1a) (by decide) (by decide)

theorem s19cap (r t : ℕ) : s19cost r t≤0 := by
  have core : s19coreCost t≤0 := by unfold s19coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s19coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s19cost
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

theorem ca8b1c65143560643 : PortOrder.Middle (edge c31c808964d389c2a) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c31c808964d389c2a) c829039d73d15c036 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,false,0), (8,6,false,0), (10,9,true,0), (11,9,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c31c808964d389c2a) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc4024e6fdf11522d : Rule (edge cd6549060a0192647) :=
  labelled_rule cd6549060a0192647 c506505ea77394bb5 c590f4a9baa278ac7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @cb1f696989f800c47) (by decide) (by decide)

def c56bc1f145b5b7c24 : Rule (edge cd6549060a0192647) :=
  labelled_rule cd6549060a0192647 c333a878e83ea8d96 caa9b670edd814cb1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cdbde895297616155 : PortOrder.Middle (edge c9553230f8c92942e) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9553230f8c92942e) cfad6b713c539346d 29 9 15 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (14,13,true,0), (15,13,true,0), (9,6,true,0), (3,2,true,0), (11,10,false,0), (12,10,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9553230f8c92942e) (edge c4781a4657d72e7b6) cfad6b713c539346d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7f1e7c13bdcf4b9b : PortOrder.Middle (edge c710ca4a0c79c21de) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c710ca4a0c79c21de) c2c396c12de8be297 20 8 11 {1}
    [(0,1,false,0), (2,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (7,5,true,0), (10,9,false,0), (11,9,false,0), (8,5,true,0), (3,1,true,0), (4,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c710ca4a0c79c21de) (edge c4781a4657d72e7b6) c2c396c12de8be297 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c09e3846f301b53f1 : Rule (edge c6ae7a28c4eb8f36d) :=
  labelled_rule c6ae7a28c4eb8f36d c506505ea77394bb5 c18b1a77fe1e9baad ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c15cc085b83a9ad78) (by decide) (by decide)

theorem c3cc2a15d1e593b31 : PortOrder.Middle (edge c68c0cb0598bb77c6) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c68c0cb0598bb77c6) c8f78a10401722df6 31 11 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (14,13,true,0), (15,13,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c68c0cb0598bb77c6) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c63af344e658710fa : PortOrder.Middle (edge c354b4c3cbec33153) 22 10 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c354b4c3cbec33153) ce1a92935dcfd5700 22 10 12 {1}
    [(0,1,false,0), (2,1,true,0), (3,1,true,0), (4,1,true,0), (5,0,true,0), (9,0,true,0), (6,5,true,0), (10,9,false,0), (11,9,false,0), (7,5,true,0), (8,5,true,0), (12,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c354b4c3cbec33153) (edge c4781a4657d72e7b6) ce1a92935dcfd5700 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c948f7dce944db172 : Rule (edge ca22c1777c45fd563) :=
  labelled_rule ca22c1777c45fd563 c506505ea77394bb5 c8df1ff4008a2c650 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c6fa1e9afee35810e) (by decide) (by decide)

theorem c1874d582669fa181 : PortOrder.Middle (edge cb7c557f1e47e421c) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb7c557f1e47e421c) ce1818aa41ecf3b9a 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (14,13,true,0), (15,13,true,0), (11,10,false,0), (12,10,false,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb7c557f1e47e421c) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4b121694715db1b3 : PortOrder.Middle (edge cb8d5269c14e2f575) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb8d5269c14e2f575) c2d5a1d065baed4d5 35 15 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (14,13,true,0), (15,13,true,0), (12,10,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb8d5269c14e2f575) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c702a7ec55343948e : Rule (edge ce25cbce3c0f1f0b8) :=
  labelled_rule ce25cbce3c0f1f0b8 c6251ff09dec8e1ec c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @cc45d6ff5b1437cc5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0c497f9530e93a4d : Rule (edge ce25cbce3c0f1f0b8) :=
  labelled_rule ce25cbce3c0f1f0b8 c610b7f39ce6e06a1 caa9b670edd814cb1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5]).get
    6 6 (by exact @c3ce7e2d578d5b7e1) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem ca2c35bb98f106125 : PortOrder.Middle (edge c4632f4104fdece77) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4632f4104fdece77) c5afc5576b33e8d31 37 17 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,false,0), (12,10,false,0), (14,13,true,0), (15,13,true,0), (9,6,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4632f4104fdece77) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cae88638fed8cc7a2 : Universal (edge c6eaf8a0284fe5abe) 14 :=
  combine_pieces c6eaf8a0284fe5abe c014a5221047c15a2 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @cc8b27ec988f3f5f0) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cf5b91ea16ac54255 : Rule (edge c12bc9d2d51907628) :=
  labelled_rule c12bc9d2d51907628 c8fc51f7eb37c7936 c5653410f4c615d03 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 7 (by exact @c9a42a21c55c730d0) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def cd4c2806aad4ffb2c : Rule (edge cbd17f4744f72641a) :=
  labelled_rule cbd17f4744f72641a c8fc51f7eb37c7936 caa9b670edd814cb1 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 6 (by exact @c9a42a21c55c730d0) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c2a0ca6e33100d007 : Universal (edge c37c00a8e60092f28) 14 :=
  combine_pieces c37c00a8e60092f28 c014a5221047c15a2 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @cc8b27ec988f3f5f0) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem s20cap (r t : ℕ) : s20cost r t≤0 := by
  have core : s20coreCost t≤0 := by unfold s20coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s20coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s20cost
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

theorem s21cap (r t : ℕ) : s21cost r t≤0 := by
  have core : s21coreCost t≤0 := by unfold s21coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s21coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s21cost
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

theorem c6a8ecd64ce65a21b : PortOrder.Middle (edge c1303f23a0f5400ac) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1303f23a0f5400ac) c829039d73d15c036 20 8 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,0,false,0), (7,6,true,0), (10,9,true,0), (11,9,true,0), (8,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1303f23a0f5400ac) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cf7a6e1907a5455bb : Rule (edge cdd996fb7208bfbb2) :=
  labelled_rule cdd996fb7208bfbb2 c506505ea77394bb5 cd456656f8dc8b4a7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c89171ff0c18b8f90) (by decide) (by decide)

theorem c8340b3974999214c : Universal (edge ca4708e71b5894c03) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge ca4708e71b5894c03) 24 _ R ht size
  intro U _ R ht size
  exact c038ece2a91537c85.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb9c96cbeb980ea73 : Universal (edge c4a4b2c061b8f4f8a) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c4a4b2c061b8f4f8a) 26 _ R ht size
  intro U _ R ht size
  exact c220590c608f33974.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c12c771970aa614be : Universal (edge c3bc113bda2ecbdfb) 30 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c3bc113bda2ecbdfb) 30 _ R ht size
  intro U _ R ht size
  exact c1908b4cae9121175.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c9d0bd4bf80ae3181 : PortOrder.Middle (edge c5bfa62bf1d37258c) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5bfa62bf1d37258c) c8f78a10401722df6 31 11 16 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5bfa62bf1d37258c) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem caf9d314bae499f4e : PortOrder.Middle (edge cc3079b2142d33bf8) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc3079b2142d33bf8) ce1818aa41ecf3b9a 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc3079b2142d33bf8) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb8d65484e44be4c9 : PortOrder.Middle (edge cb95a459f85176ef1) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb95a459f85176ef1) c2d5a1d065baed4d5 35 15 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb95a459f85176ef1) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf3868662e61a244c : PortOrder.Middle (edge c5f4112f35cdad358) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5f4112f35cdad358) c5afc5576b33e8d31 37 17 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5f4112f35cdad358) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2453ed040d33de7f : Rule (edge cb360f84607801e9a) :=
  labelled_rule cb360f84607801e9a c8fc51f7eb37c7936 c8436cd5ab7e67588 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 11 (by exact @c9a42a21c55c730d0) (by exact @cd9a257c447c0be80) (by decide) (by decide)

def cf1d38d1b6346dfff : Rule (edge c7f00e845b8c86435) :=
  labelled_rule c7f00e845b8c86435 c8fc51f7eb37c7936 c3f6352820471d48b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 5 (by exact @c9a42a21c55c730d0) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem cf3482d901cfe5a4a : Universal (edge c12e16300403f7d51) 14 :=
  combine_pieces c12e16300403f7d51 c014a5221047c15a2 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 4 (by exact @cc8b27ec988f3f5f0) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cb50c4771d90060a7 : Universal (edge c83714ccc6559b3bf) 14 :=
  combine_pieces c83714ccc6559b3bf c014a5221047c15a2 c16af6cb373df6c9c ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @cc8b27ec988f3f5f0) (by exact @c530a9deb52db3927) (by decide) (by decide)

def c379da94d230daecb : Rule (edge cf2b1a7609b0f7e08) :=
  labelled_rule cf2b1a7609b0f7e08 c8fc51f7eb37c7936 cee8895feae93952d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 9 (by exact @c9a42a21c55c730d0) (by exact @c83e4922c886860f1) (by decide) (by decide)

noncomputable def cd313f46183de35c6 : PortOrder.Rule (edge c4af74ea12235dcb3) :=
  PortOrder.labelled c4af74ea12235dcb3 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c703d2ef855a6461f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c703d2ef855a6461f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c0be589a98ff180e4) (by exact @c7227043c9b76d235))
    c878616b35de29a92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4af74ea12235dcb3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c703d2ef855a6461f c506505ea77394bb5) p)) (c878616b35de29a92 e.1) (c878616b35de29a92 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s22cap (r t : ℕ) : s22cost r t≤1 := by
  have core : s22coreCost t≤0 := by unfold s22coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s22coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s22cost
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

theorem s23cap (r t : ℕ) : s23cost r t≤1 := by
  have core : s23coreCost t≤0 := by unfold s23coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s23coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s23cost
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

noncomputable def c515331bed3270fc4 : PortOrder.Rule (edge cbd3f94cc220e7a6c) :=
  PortOrder.labelled cbd3f94cc220e7a6c (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 8 0) (PortOrder.four 0 10 8 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2ab10863021ede9e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2ab10863021ede9e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @caa851183533f2767) (by exact @c7227043c9b76d235))
    cb8ef870f1b1de053 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbd3f94cc220e7a6c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2ab10863021ede9e c506505ea77394bb5) p)) (cb8ef870f1b1de053 e.1) (cb8ef870f1b1de053 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s24cap (r t : ℕ) : s24cost r t≤0 := by
  have core : s24coreCost t≤0 := by unfold s24coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s24coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s24cost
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

theorem c8878e58b93160ac8 : PortOrder.Middle (edge c4338381d8aff4486) 21 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4338381d8aff4486) c829039d73d15c036 21 9 10 {2}
    [(1,2,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,false,0), (6,1,false,0), (9,0,false,0), (10,9,true,0), (11,9,true,0), (7,6,false,0), (8,6,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4338381d8aff4486) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c44b01d63b2aa9f33 : Rule (edge c88dd149036209be0) :=
  labelled_rule c88dd149036209be0 c506505ea77394bb5 c422d08ea43d2d650 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c9e90ac2fa125df5c) (by decide) (by decide)

def c780a6450879caac4 : Rule (edge c88dd149036209be0) :=
  labelled_rule c88dd149036209be0 c6908af8c87dfe9b6 c3f6352820471d48b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @cad6b16d14ebaaee9) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem s25cap (r t : ℕ) : s25cost r t≤0 := by
  have core : s25coreCost t≤0 := by unfold s25coreCost; omega
  by_cases enough : 6≤r+2*t+0
  · have fallback : max (s25coreCost t) (6-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s25cost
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

theorem cda7f86eaba0533a1 : PortOrder.Middle (edge cc0f6baaa13ea93f6) 20 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc0f6baaa13ea93f6) c829039d73d15c036 20 8 11 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (9,0,true,0), (7,6,false,0), (8,6,false,0), (10,9,false,0), (11,9,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc0f6baaa13ea93f6) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c2bbbbed5ce70aeea : Rule (edge c9f92b8c721cb06d1) :=
  labelled_rule c9f92b8c721cb06d1 c6908af8c87dfe9b6 c5653410f4c615d03 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @cad6b16d14ebaaee9) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c9b24b789accf7d3e : PortOrder.Middle (edge c34d5fa2fdbf2a8d9) 29 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c34d5fa2fdbf2a8d9) cfad6b713c539346d 29 9 15 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (14,13,false,0), (15,13,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c34d5fa2fdbf2a8d9) (edge c4781a4657d72e7b6) cfad6b713c539346d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbe1427f18a821380 : PortOrder.Middle (edge cf8efd7f2279704ca) 22 8 13 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf8efd7f2279704ca) c9706accb0182f19d 22 8 13 {2}
    [(1,2,false,0), (0,1,true,0), (6,1,true,0), (10,0,true,0), (7,6,true,0), (8,6,true,0), (11,10,false,0), (12,10,false,0), (9,6,true,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf8efd7f2279704ca) (edge c4781a4657d72e7b6) c9706accb0182f19d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 11 13 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb2126c31513eb970 : Universal (edge c499c02101933df31) 14 :=
  combine_pieces c499c02101933df31 caa9b670edd814cb1 c920c1ae73cb5d2dc ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3]).get
    6 10 (by exact @c834a1ebfbea65086) (by exact @c75ecb84c8f71f6c3) (by decide) (by decide)

def cf009a98d8224f9dc : Rule (edge c00b1a30da68c93f8) :=
  labelled_rule c00b1a30da68c93f8 c333a878e83ea8d96 cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

def c1c421b72e80b5028 : Rule (edge c8e090634c3e3b467) :=
  labelled_rule c8e090634c3e3b467 c333a878e83ea8d96 cf1f99497ee7ca63e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 5 (by exact @c23283b870e88006f) (by exact @ca9dd0f6903a9b005) (by decide) (by decide)

def cb5ab2719e3283399 : Rule (edge c11eb112e3dbca5cf) :=
  labelled_rule c11eb112e3dbca5cf c318e866e782d32cc cf1f99497ee7ca63e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @cdc2b1b079392c4a9) (by exact @ca9dd0f6903a9b005) (by decide) (by decide)

def c5082aeffc653da72 : Rule (edge c11eb112e3dbca5cf) :=
  labelled_rule c11eb112e3dbca5cf c506505ea77394bb5 c7dcea943d1a44ce4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c4834e8bfc855a6d2) (by decide) (by decide)

def c97a6d5b9691470e6 : Rule (edge c8e090634c3e3b467) :=
  labelled_rule c8e090634c3e3b467 c318e866e782d32cc cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

def cee1a89ca2edbff85 : Rule (edge cca416bd213ba979a) :=
  labelled_rule cca416bd213ba979a c6908af8c87dfe9b6 c5f5b94c6e2d557f1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @c50b7112508afef0b) (by decide) (by decide)

theorem c3b843469a5e9a1b6 : PortOrder.Middle (edge c33c399ee627bdb88) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c33c399ee627bdb88) c8f78a10401722df6 31 11 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (14,13,false,0), (15,13,false,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c33c399ee627bdb88) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5c5a6506f3283f73 : PortOrder.Middle (edge c5459fc1fe91d7594) 24 10 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5459fc1fe91d7594) c5d4a2e298bf6ddf7 24 10 14 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,true,0), (7,6,true,0), (11,10,false,0), (12,10,false,0), (8,6,true,0), (9,6,true,0), (5,2,true,0), (13,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5459fc1fe91d7594) (edge c4781a4657d72e7b6) c5d4a2e298bf6ddf7 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf0f8a7d38b2c7c8c : Universal (edge ca65f3752dd371085) 15 :=
  combine_pieces ca65f3752dd371085 c7f26bb9220e70106 cf11fd80c11d4b45a ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4]).get
    8 10 (by exact @ccc703347109a2ab0) (by exact @c072bea65a6b46345) (by decide) (by decide)

def c0c20d128be42c76c : Rule (edge cc531cd430a192b5d) :=
  labelled_rule cc531cd430a192b5d c4038fb9b25c265fd cb0d132f76ada3f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @cdcc3b1dbe086faa5) (by decide) (by decide)

def c0721e4f09eae4dd4 : Rule (edge c94a32a1f616cabde) :=
  labelled_rule c94a32a1f616cabde c4038fb9b25c265fd cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

def c2e3eb47a3e2a425d : Rule (edge c94a32a1f616cabde) :=
  labelled_rule c94a32a1f616cabde c506505ea77394bb5 cd3ad4626794cfc9c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c7ae65c9020222273) (by decide) (by decide)

theorem cafafe59bd9034fe1 : PortOrder.Middle (edge cffcf075fe9f1d7ca) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cffcf075fe9f1d7ca) ce1818aa41ecf3b9a 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (14,13,false,0), (15,13,false,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cffcf075fe9f1d7ca) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6b3679feede5bcb4 : PortOrder.Middle (edge c9a9354814c6d00bb) 26 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9a9354814c6d00bb) cff6dfc1af00e942a 26 12 15 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,true,0), (11,10,false,0), (12,10,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (14,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9a9354814c6d00bb) (edge c4781a4657d72e7b6) cff6dfc1af00e942a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c29c3c9168ce5f8f2 : Universal (edge cd32b3c611eef6386) 16 :=
  combine_pieces cd32b3c611eef6386 c7517c4eb6b9365ab cf11fd80c11d4b45a ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5]).get
    10 10 (by exact @c33502228f278a7e3) (by exact @c072bea65a6b46345) (by decide) (by decide)

def c8e29e5d29f64ef49 : Rule (edge c1f452eea28d06712) :=
  labelled_rule c1f452eea28d06712 c23c160a343dda29e cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

theorem c50c3aa606132e2cf : Universal (edge c67f448123e00458b) 10 :=
  combine_pieces c67f448123e00458b c7517c4eb6b9365ab ca8187bd67f96cef0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    10 4 (by exact @c33502228f278a7e3) (by exact @cdd91e32f959088bd) (by decide) (by decide)

def cea31e0601473d0a8 : Rule (edge c5f81bba22ab4a871) :=
  labelled_rule c5f81bba22ab4a871 c23c160a343dda29e cf1f99497ee7ca63e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @ca9dd0f6903a9b005) (by decide) (by decide)

theorem c7fa9f2914c26da5f : PortOrder.Middle (edge c237a5695076f5ccc) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c237a5695076f5ccc) c2d5a1d065baed4d5 35 15 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,1,true,0), (13,0,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,false,0), (12,10,false,0), (14,13,false,0), (15,13,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c237a5695076f5ccc) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7bbfa684e5694889 : Rule (edge c9807b9b66ba22740) :=
  labelled_rule c9807b9b66ba22740 c610b7f39ce6e06a1 cc531506281b4af44 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4, .inl 5]).get
    6 8 (by exact @c3ce7e2d578d5b7e1) (by exact @cdba02a2d3fcc6a33) (by decide) (by decide)

def ca91dca279a8a437c : Rule (edge c9807b9b66ba22740) :=
  labelled_rule c9807b9b66ba22740 c333a878e83ea8d96 ca4aa61a30b4f6492 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c8cd20e32bd290da7) (by decide) (by decide)

def ca4d10b516caeb207 : Rule (edge c152534c1ae17280f) :=
  labelled_rule c152534c1ae17280f c610b7f39ce6e06a1 cf1f99497ee7ca63e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3, .inl 4, .inl 5]).get
    6 5 (by exact @c3ce7e2d578d5b7e1) (by exact @ca9dd0f6903a9b005) (by decide) (by decide)

theorem cec46ce5b80923865 : Universal (edge c5f037a3c0115d4a3) 12 :=
  combine_pieces c5f037a3c0115d4a3 c69d8d0d152c89ee5 ca8187bd67f96cef0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    12 4 (by exact @cc9f72d394a53c4be) (by exact @cdd91e32f959088bd) (by decide) (by decide)

theorem c3dd8a558727b905e : PortOrder.Middle (edge c7058391c35b9409f) 31 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7058391c35b9409f) cd2ee10a4e4e0d123 31 14 19 {10}
    [(1,10,true,0), (11,10,true,0), (0,1,false,0), (2,1,false,0), (6,1,false,0), (13,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7058391c35b9409f) (edge c4781a4657d72e7b6) cd2ee10a4e4e0d123 {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3e394a1862edd6a3 : PortOrder.Middle (edge c0b70f77b94a3944f) 28 9 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0b70f77b94a3944f) c6af4905a8498c04b 28 9 15 {5}
    [(1,5,false,0), (6,5,true,0), (0,1,true,0), (2,1,true,0), (9,1,true,0), (12,0,true,0), (3,2,true,0), (4,2,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (14,12,false,0), (7,5,true,0), (15,2,false,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0b70f77b94a3944f) (edge c4781a4657d72e7b6) c6af4905a8498c04b {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0bd319d588d8c0bf : Universal (edge c8421b4c4b5211b41) 12 :=
  combine_pieces c8421b4c4b5211b41 c39922b1b82fd3bdd c58c11e0b500981fb ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @c9004a5349cb87ba0) (by decide) (by decide)

theorem c77eec3e5bf549490 : PortOrder.Middle (edge c6c0ef0a18f9a26c3) 21 9 12 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6c0ef0a18f9a26c3) c90381df95bef2af1 21 9 12 {2}
    [(1,2,false,0), (12,2,false,0), (0,1,true,0), (5,1,true,0), (9,0,true,0), (6,5,true,0), (10,9,false,0), (11,9,false,0), (7,5,true,0), (8,5,true,0), (3,2,true,0), (4,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6c0ef0a18f9a26c3) (edge c4781a4657d72e7b6) c90381df95bef2af1 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 12 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cecb7285ce531ad4d : Universal (edge c56badc2c619df6ed) 13 :=
  combine_pieces c56badc2c619df6ed caa9b670edd814cb1 c73a906e477b7c259 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 1, .inl 2, .inl 3, .inr 7]).get
    6 9 (by exact @c834a1ebfbea65086) (by exact @c6b6582bb8a2b2458) (by decide) (by decide)

def c9900f0662d4f2f12 : Rule (edge c2a170f378c25928b) :=
  labelled_rule c2a170f378c25928b c506505ea77394bb5 c25ceaa8fb88a1662 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cd0ada93ae29a63b3) (by decide) (by decide)

def ce5fd532adb07ea8a : Rule (edge c2a170f378c25928b) :=
  labelled_rule c2a170f378c25928b c333a878e83ea8d96 c80fa4cf0cf6edc48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @ccacf6d7ae3b9876a) (by decide) (by decide)

def c2cfc55d9f58a1259 : Rule (edge c7791b74b14434f96) :=
  labelled_rule c7791b74b14434f96 c6908af8c87dfe9b6 c25ceaa8fb88a1662 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    4 12 (by exact @cad6b16d14ebaaee9) (by exact @cd0ada93ae29a63b3) (by decide) (by decide)

theorem c3d2db30cbd1a3db8 : PortOrder.Middle (edge ce0fe16b22eae0f39) 19 8 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce0fe16b22eae0f39) ce2b3d4b99a02bd60 19 8 11 {1}
    [(0,1,false,0), (11,1,false,0), (4,0,true,0), (8,0,true,0), (5,4,true,0), (9,8,false,0), (10,8,false,0), (6,4,true,0), (7,4,true,0), (2,1,true,0), (3,1,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce0fe16b22eae0f39) (edge c4781a4657d72e7b6) ce2b3d4b99a02bd60 {1} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9b847769624d0ec8 : Rule (edge c8f5adcb3d66f1fd7) :=
  labelled_rule c8f5adcb3d66f1fd7 c506505ea77394bb5 c616ce74b50688be9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c118a834c00b865ec) (by decide) (by decide)

def cb7155efedb0e1e53 : Rule (edge c8f5adcb3d66f1fd7) :=
  labelled_rule c8f5adcb3d66f1fd7 c333a878e83ea8d96 c0b3ade511881797e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @cb728de7c6dd3bc3f) (by decide) (by decide)

theorem c9f651785937172ba : PortOrder.Middle (edge c441e9ce788a1acb1) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c441e9ce788a1acb1) cecb529ff0f6ebfbf 33 15 19 {10}
    [(1,10,true,0), (11,10,true,0), (0,1,false,0), (2,1,false,0), (6,1,false,0), (13,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (17,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c441e9ce788a1acb1) (edge c4781a4657d72e7b6) cecb529ff0f6ebfbf {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf0ee6deab69a46f7 : PortOrder.Middle (edge c459ef7adf85ce91e) 29 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c459ef7adf85ce91e) cf2588bf6310d0df5 29 10 16 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (9,1,true,0), (12,0,true,0), (7,6,true,0), (8,6,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (14,12,false,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (15,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c459ef7adf85ce91e) (edge c4781a4657d72e7b6) cf2588bf6310d0df5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc32429031f2986bd : Universal (edge cbb368a05b5d4b5d4) 11 :=
  combine_pieces cbb368a05b5d4b5d4 caa9b670edd814cb1 c9a03f61ec1cc9049 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c834a1ebfbea65086) (by exact @cf8f41e161e93919a) (by decide) (by decide)

def c7e901383d8f119f3 : Rule (edge cc865e2e7424f72ed) :=
  labelled_rule cc865e2e7424f72ed cc2fedb6d404794be c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 0 (by exact @c950063935ea380d6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c91e37b6129897c2f : Rule (edge cc865e2e7424f72ed) :=
  labelled_rule cc865e2e7424f72ed c6908af8c87dfe9b6 ce184b2d5dc92059c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 0, .inl 1, .inl 2]).get
    4 3 (by exact @cad6b16d14ebaaee9) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def cb16575a5a08143fb : Rule (edge ca7e3d063d2a13046) :=
  labelled_rule ca7e3d063d2a13046 c357f79414889e852 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cf0608bfb42afa10c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cda348568441ec8e1 : Rule (edge ca7e3d063d2a13046) :=
  labelled_rule ca7e3d063d2a13046 c4038fb9b25c265fd ce8b963c1915a72a9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c2f91c2b3156d2f73) (by decide) (by decide)

noncomputable def c038ec3d1960d7192 : PortOrder.Rule (edge cef89b38643d5f28f) :=
  PortOrder.labelled cef89b38643d5f28f (PortOrder.four 2 0 7 0) (PortOrder.four 2 0 8 0) (PortOrder.four 9 0 8 0)
    (PortOrder.forests c318e866e782d32cc c506505ea77394bb5 c2ab10863021ede9e c506505ea77394bb5) (PortOrder.four_bounds c318e866e782d32cc c506505ea77394bb5 c2ab10863021ede9e c506505ea77394bb5 (by exact @cdc2b1b079392c4a9) (by exact @c7227043c9b76d235) (by exact @caa851183533f2767) (by exact @c7227043c9b76d235))
    ccc3f6fff92e36e17 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cef89b38643d5f28f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c318e866e782d32cc c506505ea77394bb5 c2ab10863021ede9e c506505ea77394bb5) p)) (ccc3f6fff92e36e17 e.1) (ccc3f6fff92e36e17 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbdf8ee1822bcd04c : PortOrder.Rule (edge cef89b38643d5f28f) :=
  PortOrder.labelled cef89b38643d5f28f (PortOrder.four 0 2 7 0) (PortOrder.four 0 2 8 0) (PortOrder.four 0 9 8 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2692899aa7e4fab6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c2692899aa7e4fab6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c0d7153a4b0805777) (by exact @c7227043c9b76d235))
    c4dda40a80828e074 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cef89b38643d5f28f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2692899aa7e4fab6 c506505ea77394bb5) p)) (c4dda40a80828e074 e.1) (c4dda40a80828e074 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c52f00812be4050e6 : PortOrder.Middle (edge cf4a17475eba0dd7c) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf4a17475eba0dd7c) c0bb689f0150e64b6 35 16 19 {10}
    [(1,10,true,0), (11,10,true,0), (0,1,false,0), (2,1,false,0), (6,1,false,0), (13,0,false,0), (3,2,false,0), (4,2,false,0), (5,2,false,0), (17,2,false,0), (18,2,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (14,13,true,0), (15,13,true,0), (12,10,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf4a17475eba0dd7c) (edge c4781a4657d72e7b6) c0bb689f0150e64b6 {10} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0c7c5a112d2568ce : PortOrder.Middle (edge c82c704e57d63512f) 26 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c82c704e57d63512f) cf249ae2b7e775a28 26 12 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (13,2,false,0), (0,1,true,0), (10,0,true,0), (11,10,false,0), (12,10,false,0), (6,1,true,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (14,2,true,0), (15,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c82c704e57d63512f) (edge c4781a4657d72e7b6) cf249ae2b7e775a28 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c457d98b90c8f0cf3 : Universal (edge c9f4474a78448ce41) 17 :=
  combine_pieces c9f4474a78448ce41 c7ee418bb889beef0 cf11fd80c11d4b45a ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 4, .inl 5, .inl 6]).get
    11 10 (by exact @cb03968306f208b9c) (by exact @c072bea65a6b46345) (by decide) (by decide)

theorem caa883ebab13c234b : Universal (edge c49f00de4144d8146) 11 :=
  combine_pieces c49f00de4144d8146 c7ee418bb889beef0 ca8187bd67f96cef0 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    11 4 (by exact @cb03968306f208b9c) (by exact @cdd91e32f959088bd) (by decide) (by decide)

def c94185429caf74711 : Rule (edge c083a6ef82af866bf) :=
  labelled_rule c083a6ef82af866bf c23c160a343dda29e cc04ad04c1f7bbc24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inl 3, .inl 4]).get
    5 6 (by exact @c3eac7d81e22cfc6b) (by exact @cf4549b082c31c862) (by decide) (by decide)

def cfba5f294a93254ff : Rule (edge c5a82fd754ddec8d5) :=
  labelled_rule c5a82fd754ddec8d5 c333a878e83ea8d96 c7588fad7f178b726 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c746a46b056f6bb43) (by decide) (by decide)

theorem c3a5f4452e6d7615e : PortOrder.Middle (edge c79c8f929dd434e9d) 30 10 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c79c8f929dd434e9d) c3cd983ee1fb0d748 30 10 16 {5}
    [(1,5,false,0), (6,5,true,0), (7,5,true,0), (0,1,true,0), (2,1,true,0), (9,1,true,0), (12,0,true,0), (3,2,true,0), (4,2,true,0), (10,9,false,0), (11,9,false,0), (13,12,false,0), (14,12,false,0), (15,2,false,0), (16,2,false,0), (8,5,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c79c8f929dd434e9d) (edge c4781a4657d72e7b6) c3cd983ee1fb0d748 {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c468b103e3612d748 : Universal (edge ce0a424399cb7fcf7) 13 :=
  combine_pieces ce0a424399cb7fcf7 c6c3316ce2b838189 c9c93459f2079f75a ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 3, .inl 4]).get
    7 8 (by exact @c86bb281a07ad575a) (by exact @c442d32321fa3db9a) (by decide) (by decide)

theorem cc316fbd067093bc6 : PortOrder.Middle (edge c64876531adb21c11) 28 8 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c64876531adb21c11) c33098f19822d0a09 28 8 15 {4}
    [(1,4,false,0), (5,4,true,0), (0,1,true,0), (2,1,true,0), (8,1,true,0), (11,0,true,0), (3,2,true,0), (14,2,false,0), (9,8,false,0), (10,8,false,0), (12,11,false,0), (13,11,false,0), (15,2,false,0), (6,4,true,0), (7,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c64876531adb21c11) (edge c4781a4657d72e7b6) c33098f19822d0a09 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c226284660dbb9cbb : Universal (edge cb5e7a8cc37fe2eb0) 12 :=
  combine_pieces cb5e7a8cc37fe2eb0 c39922b1b82fd3bdd c60f704b5d437bfdb ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @cefdd6906f25b5406) (by decide) (by decide)

theorem ce59943ec0c5abe60 : PortOrder.Middle (edge cb672c5e4ca601eda) 26 8 14 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb672c5e4ca601eda) ce7efb9c2eab6b6db 26 8 14 {3}
    [(1,3,false,0), (0,1,true,0), (2,1,true,0), (7,1,true,0), (10,0,true,0), (13,2,false,0), (14,2,false,0), (8,7,false,0), (9,7,false,0), (11,10,false,0), (12,10,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb672c5e4ca601eda) (edge c4781a4657d72e7b6) ce7efb9c2eab6b6db {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 13 14 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8720d4d46412de0c : Universal (edge ccb89d19304ba995e) 11 :=
  combine_pieces ccb89d19304ba995e c39922b1b82fd3bdd cc70c8f6c7a89cbd4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @c34aafbf8d59ac7a3) (by decide) (by decide)

theorem c92e80fd08f9287c2 : PortOrder.Middle (edge c4efcaa18978d2c1a) 18 6 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4efcaa18978d2c1a) cf8893fdf69daad6d 18 6 10 {2}
    [(0,2,false,0), (1,0,true,0), (6,0,true,0), (9,1,false,0), (10,1,false,0), (7,6,false,0), (8,6,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4efcaa18978d2c1a) (edge c4781a4657d72e7b6) cf8893fdf69daad6d {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem s26cap (r t : ℕ) : s26cost r t≤1 := by
  have core : s26coreCost t≤0 := by unfold s26coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s26coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s26cost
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

theorem s27cap (r t : ℕ) : s27cost r t≤1 := by
  have core : s27coreCost t≤0 := by unfold s27coreCost; omega
  by_cases enough : 5≤r+2*t+1
  · have fallback : max (s27coreCost t) (5-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s27cost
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

theorem ca89085d8a7d9ada5 : PortOrder.Middle (edge cc9e403fabd418a60) 20 9 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc9e403fabd418a60) c829039d73d15c036 20 9 11 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,0,false,0), (7,6,true,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,6,true,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc9e403fabd418a60) (edge c4781a4657d72e7b6) c829039d73d15c036 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c7e77c92d37935669 : Rule (edge c124b9397d1f11647) :=
  labelled_rule c124b9397d1f11647 c5cd67f48ab915b81 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c44c8006c33257488) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cefa9df9a490040c1 : PortOrder.Rule (edge c5edbdb8126376f66) :=
  PortOrder.labelled c5edbdb8126376f66 (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 10 0) (PortOrder.four 0 11 10 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c047e6f038eb6aad5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c047e6f038eb6aad5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c2179a2a6d19f64b2) (by exact @c7227043c9b76d235))
    c3d5dc57bd2320c5c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5edbdb8126376f66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c047e6f038eb6aad5 c506505ea77394bb5) p)) (c3d5dc57bd2320c5c e.1) (c3d5dc57bd2320c5c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cefb6dd662d4818c9 : Universal (edge cdde628a3d5e4b51d) 13 :=
  combine_pieces cdde628a3d5e4b51d cef3d0531cd5e5074 cab42cd3792d44b17 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    12 6 (by exact @c7d2677b98c40522e) (by exact @c49522fa03184e468) (by decide) (by decide)

noncomputable def c772060622939dbdc : PortOrder.Rule (edge ca3d9a3acef6d5321) :=
  PortOrder.labelled ca3d9a3acef6d5321 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca3d9a3acef6d5321.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c990ca3abefcbc75c c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def caf64a4f8b1ddc27e : PortOrder.Rule (edge c84c551679c009659) :=
  PortOrder.labelled c84c551679c009659 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c84c551679c009659.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c990ca3abefcbc75c c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c18085712c5a5c87d : PortOrder.Rule (edge c29bfc6d15aa80245) :=
  PortOrder.labelled c29bfc6d15aa80245 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c29bfc6d15aa80245.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c990ca3abefcbc75c c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2732671f1e5aa4cd : PortOrder.Rule (edge c9c8551ce28e8edf1) :=
  PortOrder.labelled c9c8551ce28e8edf1 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9c8551ce28e8edf1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c990ca3abefcbc75c c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c43560f87f8073f9c : PortOrder.Rule (edge c87be5774dd47fd74) :=
  PortOrder.labelled c87be5774dd47fd74 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c87be5774dd47fd74.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c990ca3abefcbc75c c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2be6b6a65ca98b35 : PortOrder.Rule (edge c8019f1c1a946d47c) :=
  PortOrder.labelled c8019f1c1a946d47c (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c990ca3abefcbc75c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c990ca3abefcbc75c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c5dda5eba85b8d802) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8019f1c1a946d47c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c990ca3abefcbc75c c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ce4e7439ca7bb1647 : PortOrder.Middle (edge ce743d932832b32d2) 29 10 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce743d932832b32d2) c089e079d809f460f 29 10 15 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (4,2,true,0), (5,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce743d932832b32d2) (edge c4781a4657d72e7b6) c089e079d809f460f {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbeecaa381bdfb732 : Universal (edge c0d1a526667ea5184) 19 :=
  combine_pieces c0d1a526667ea5184 c6cfb5d936be5b403 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    14 10 (by exact @c9a3e35fd995b5842) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c11a08ae678ee81db : PortOrder.Middle (edge c56e1aabd65aaae8a) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c56e1aabd65aaae8a) ca19edd503e3ee101 31 11 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c56e1aabd65aaae8a) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7955985e1eb150a5 : Universal (edge c362eeaac93c37d90) 20 :=
  combine_pieces c362eeaac93c37d90 c433ff8a55ed93c12 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @c62386c8c3c783c53) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c41bcc56668f5b260 : PortOrder.Middle (edge c67666784e286c70d) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c67666784e286c70d) c14723bfe0675eb86 33 13 17 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c67666784e286c70d) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3402b6a4e94e2c34 : PortOrder.Middle (edge c0b3775ac9a0867e2) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0b3775ac9a0867e2) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0b3775ac9a0867e2) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c50ecabe941d954c0 : Universal (edge cf28ef7a57fd837fe) 13 :=
  combine_pieces cf28ef7a57fd837fe c66fe8c4eedcf99b7 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @c05e2d8f6662d9e7a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c48aea4d5ec4829f9 : PortOrder.Middle (edge c23901697193a724b) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c23901697193a724b) c5afc5576b33e8d31 37 17 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,10,true,0), (9,6,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c23901697193a724b) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ccc10e9401d2ab78c : Universal (edge ce32e6dbac28f452d) 21 :=
  combine_pieces ce32e6dbac28f452d c7fad7dbefe3c57fe c36b3741798c54f4c ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @c4e779bf0a02d3a83) (by exact @c8da6132edc5bd317) (by decide) (by decide)

theorem cf3e8a5015196c999 : PortOrder.Middle (edge cea6692591df14c67) 31 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cea6692591df14c67) ca19edd503e3ee101 31 11 16 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cea6692591df14c67) (edge c4781a4657d72e7b6) ca19edd503e3ee101 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca0d9343bd08bf56e : PortOrder.Middle (edge c6a8d4e4b2a60319b) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6a8d4e4b2a60319b) c14723bfe0675eb86 33 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (17,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6a8d4e4b2a60319b) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0cc74387dcdbfc91 : PortOrder.Middle (edge c4925931941876c50) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c4925931941876c50) c2d5a1d065baed4d5 35 15 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,6,true,0), (18,2,true,0), (16,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c4925931941876c50) (edge c4781a4657d72e7b6) c2d5a1d065baed4d5 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce04640d12fa5238c : PortOrder.Middle (edge c767533bf655ec19e) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c767533bf655ec19e) c14723bfe0675eb86 33 13 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,true,0), (8,6,true,0), (9,6,true,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (16,2,false,0), (17,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c767533bf655ec19e) (edge c4781a4657d72e7b6) c14723bfe0675eb86 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cff838b54336b5853 : Universal (edge cb1458b339d227420) 21 :=
  combine_pieces cb1458b339d227420 cc511fa904283d54c c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 10 (by exact @c0c4524a8c7e23edf) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem s28cap (r t : ℕ) : s28cost r t≤0 := by
  have core : s28coreCost t≤0 := by unfold s28coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s28coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s28cost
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

theorem s29cap (r t : ℕ) : s29cost r t≤0 := by
  have core : s29coreCost t≤0 := by unfold s29coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s29coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s29cost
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

noncomputable def ca101f0310558f0f8 : PortOrder.Rule (edge c339d8496bcfa9d55) :=
  PortOrder.labelled c339d8496bcfa9d55 (PortOrder.four 0 3 7 0) (PortOrder.four 0 3 10 0) (PortOrder.four 0 10 10 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9d3f2404eafbdf6e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9d3f2404eafbdf6e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c73191d4ac1956226) (by exact @c7227043c9b76d235))
    c7f085d2ce4cf811e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c339d8496bcfa9d55.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9d3f2404eafbdf6e c506505ea77394bb5) p)) (c7f085d2ce4cf811e e.1) (c7f085d2ce4cf811e e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c8ac9ca680e78c2b6 : PortOrder.Middle (edge cf2af0047e197f9e1) 24 11 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf2af0047e197f9e1) c28247948f3c66583 24 11 15 {3}
    [(2,3,true,0), (4,3,true,0), (5,3,true,0), (0,2,false,0), (1,2,false,0), (7,1,true,0), (8,7,false,0), (12,7,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf2af0047e197f9e1) (edge c4781a4657d72e7b6) c28247948f3c66583 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 12 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce672ba19412392b0 : Universal (edge c94723d537edb3839) 13 :=
  combine_pieces c94723d537edb3839 cef3d0531cd5e5074 ccfe9346a89f10f18 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @c7d2677b98c40522e) (by exact @c2f6b88546a6ef308) (by decide) (by decide)

theorem c210b7f60b1baaa8f : Universal (edge cf46702854835fbc6) 16 :=
  combine_pieces cf46702854835fbc6 c5ddd5c13f98b8f81 c4bb70e681c145d41 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    10 10 (by exact @c32a096cfe7a315f3) (by exact @cdbd496868d0b529b) (by decide) (by decide)

theorem cd7334cbefec76e49 : Universal (edge c01653013c086ebb6) 13 :=
  combine_pieces c01653013c086ebb6 cef3d0531cd5e5074 c7f91bc8f23d804c8 ([.inr 0, .inl 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 5]).get
    12 6 (by exact @c7d2677b98c40522e) (by exact @c37689c9c0f4d7144) (by decide) (by decide)

theorem c739895c025db614e : Universal (edge c08e3da87564837ec) 13 :=
  combine_pieces c08e3da87564837ec cef3d0531cd5e5074 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @c7d2677b98c40522e) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

noncomputable def c8d1fa9cd5429a1c4 : PortOrder.Rule (edge c9a2f05b087a0f332) :=
  PortOrder.labelled c9a2f05b087a0f332 (PortOrder.four 0 11 3 0) (PortOrder.four 0 13 3 0) (PortOrder.four 0 13 14 0)
    (PortOrder.forests c506505ea77394bb5 c36b3741798c54f4c c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c36b3741798c54f4c c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c8da6132edc5bd317) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c33550129959ecc92 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a2f05b087a0f332.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c36b3741798c54f4c c333a878e83ea8d96 c506505ea77394bb5) p)) (c33550129959ecc92 e.1) (c33550129959ecc92 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3caacbe082392d84 : PortOrder.Middle (edge c231eb590c84a362b) 31 11 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c231eb590c84a362b) c8f78a10401722df6 31 11 17 {2}
    [(1,2,false,0), (3,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (4,2,true,0), (5,2,true,0), (16,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c231eb590c84a362b) (edge c4781a4657d72e7b6) c8f78a10401722df6 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7e6db01441c0a85e : Universal (edge c3b57f6b57ee72e5d) 18 :=
  combine_pieces c3b57f6b57ee72e5d cd44f966a45cc99ab c6ff3a00a07d5b357 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8]).get
    12 11 (by exact @ceb311bbe4db571c9) (by exact @c1e6109e2a7e284a3) (by decide) (by decide)

theorem c55efdb2563a68f54 : Universal (edge c7f58aa1e52b89dfd) 20 :=
  combine_pieces c7f58aa1e52b89dfd cc5fdeacce5ebe680 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    16 10 (by exact @c0d9f7fc88da4ac43) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c17be8d66ab09eb9d : PortOrder.Middle (edge c8fe1cb693f1cb9f1) 33 12 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8fe1cb693f1cb9f1) ce1818aa41ecf3b9a 33 12 18 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (5,2,true,0), (16,2,true,0), (17,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8fe1cb693f1cb9f1) (edge c4781a4657d72e7b6) ce1818aa41ecf3b9a {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c679b91b0c93e5fb4 : Universal (edge c9e2cf1bb5278f819) 12 :=
  combine_pieces c9e2cf1bb5278f819 c21d6b4b6e2e72874 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5]).get
    10 6 (by exact @c96a43e456a0e89a4) (by exact @c066a270a282d42d0) (by decide) (by decide)

def ccf8fbc70cdd9fda7 : Rule (edge c5c6a01b68ef7f63f) :=
  labelled_rule c5c6a01b68ef7f63f cea7a6733ce67af7c c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c15108f710bfea824) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca5046ed15023c9ce : Rule (edge c5c6a01b68ef7f63f) :=
  labelled_rule c5c6a01b68ef7f63f cae44a7f27cdab4cf c23c160a343dda29e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4)]).get
    8 5 (by exact @ca6fc69eb2a5240a9) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cf7e7bd0764a35084 : PortOrder.Middle (edge c7cf82ecde0975313) 36 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7cf82ecde0975313) c63f68e4fceee45b4 36 14 19 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,2,true,0), (18,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7cf82ecde0975313) (edge c4781a4657d72e7b6) c63f68e4fceee45b4 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4ad3226a56a898c1 : Universal (edge c12c14c9a5018381c) 13 :=
  combine_pieces c12c14c9a5018381c c66fe8c4eedcf99b7 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @c05e2d8f6662d9e7a) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c44a525c12f25e99c : Rule (edge c0e9b2fec2a2f1403) :=
  labelled_rule c0e9b2fec2a2f1403 cae44a7f27cdab4cf c610b7f39ce6e06a1 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    8 6 (by exact @ca6fc69eb2a5240a9) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c3a4562e69e2f94fb : PortOrder.Middle (edge cffb7e3cb6ad4bf2c) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cffb7e3cb6ad4bf2c) c5afc5576b33e8d31 37 15 20 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (17,2,true,0), (18,2,true,0), (19,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cffb7e3cb6ad4bf2c) (edge c4781a4657d72e7b6) c5afc5576b33e8d31 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfdb066925aec5370 : Universal (edge c10878cb4510280e4) 14 :=
  combine_pieces c10878cb4510280e4 c7fad7dbefe3c57fe c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @c4e779bf0a02d3a83) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c80a620451cb41e72 : Rule (edge c1af6b6894d859906) :=
  labelled_rule c1af6b6894d859906 cae44a7f27cdab4cf c8fc51f7eb37c7936 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    8 7 (by exact @ca6fc69eb2a5240a9) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ccb2eb42c089ff375 : PortOrder.Middle (edge ce79217ca34e5e2b6) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge ce79217ca34e5e2b6) cf0a9827919f10a0b 39 17 21 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (15,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (18,2,true,0), (19,2,true,0), (20,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ce79217ca34e5e2b6) (edge c4781a4657d72e7b6) cf0a9827919f10a0b {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c32a0e54e132f7035 : Universal (edge cce36e44c26a07973) 16 :=
  combine_pieces cce36e44c26a07973 c2173d6f991883e70 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c7296313d02fa6288) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c91afb7d9cd741c08 : Rule (edge c6f1bb928ec8a7835) :=
  labelled_rule c6f1bb928ec8a7835 cae44a7f27cdab4cf c0ac2352b3caf5ecb ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    8 8 (by exact @ca6fc69eb2a5240a9) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c57317c0673083f8a : PortOrder.Middle (edge cc7a67001303af2b4) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc7a67001303af2b4) c5df335bb6763a733 41 19 22 {2}
    [(1,2,false,0), (3,2,true,0), (4,2,true,0), (5,2,true,0), (16,2,true,0), (17,2,true,0), (18,2,true,0), (19,2,true,0), (0,1,true,0), (6,1,true,0), (10,0,false,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (11,10,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,10,true,0), (20,2,true,0), (21,2,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc7a67001303af2b4) (edge c4781a4657d72e7b6) c5df335bb6763a733 {2} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c499f8d46715585ce : Rule (edge c1d0a5ce3e737cf8a) :=
  labelled_rule c1d0a5ce3e737cf8a cae44a7f27cdab4cf c24ffee5d32aab04e ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    8 9 (by exact @ca6fc69eb2a5240a9) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer01x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def cacc4b964d8db0c48 : Rule (edge cf9afa69724ed1c1d) :=
  labelled_rule cf9afa69724ed1c1d c8fc51f7eb37c7936 c5e0879868d54599a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 3 (by exact @c9a42a21c55c730d0) (by exact @c2938e228a1d0fad0) (by decide) (by decide)

def c69a12c428fc497f9 : Rule (edge ca2bb61f200a52868) :=
  labelled_rule ca2bb61f200a52868 c8fc51f7eb37c7936 c318e866e782d32cc ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 2 (by exact @c9a42a21c55c730d0) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ca537baecd7eab039 : PortOrder.Middle (edge cfa556f3abea5571a) 33 14 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfa556f3abea5571a) ce7bceae58d766e46 33 14 20 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (14,11,true,0), (15,11,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfa556f3abea5571a) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc7521b6395e3a666 : Universal (edge c85cf9494f68a28a4) 19 :=
  combine_pieces c85cf9494f68a28a4 cf0e865b3e17bb82a ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    13 11 (by exact @cf9c49d22b1bf9530) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c029d5e3cfb604634 : Universal (edge c214a6296232cbfa3) 15 :=
  combine_pieces c214a6296232cbfa3 ccc69094f58b0e629 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @ced92ef259ae94775) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c06079da4812425fb : PortOrder.Middle (edge c9969e3f533dd1769) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9969e3f533dd1769) ccd2f6eac22fccee3 37 16 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,true,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (18,3,false,0), (19,3,false,0), (15,11,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9969e3f533dd1769) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def ca9534b324f16abf9 : Rule (edge c79c1ba42a2237d4c) :=
  labelled_rule c79c1ba42a2237d4c c23c160a343dda29e c172e4b305cc7c09e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @cdaf4d2c6cc1d1fcc) (by decide) (by decide)

theorem caffd98a206630d02 : PortOrder.Middle (edge c0f41c4ba3246f238) 35 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0f41c4ba3246f238) c05a36d9339086429 35 15 20 {3}
    [(2,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,false,0), (10,8,false,0), (15,11,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0f41c4ba3246f238) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cb639fbfa39a3b8d4 : Rule (edge c362ab4eced231021) :=
  labelled_rule c362ab4eced231021 c333a878e83ea8d96 c97655afd089ea702 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c3aefcf075e036cc5) (by decide) (by decide)

theorem cc13f3fea68906384 : PortOrder.Middle (edge c7df8c8389abae15e) 21 6 11 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7df8c8389abae15e) c842722cc6685100a 21 6 11 {3}
    [(2,3,true,0), (11,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (8,7,true,0), (12,3,true,0), (9,8,false,0), (10,8,false,0), (13,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7df8c8389abae15e) (edge c4781a4657d72e7b6) c842722cc6685100a {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 11 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c9d92ca2d573bbcb5 : Rule (edge c7df8c8389abae15e) :=
  labelled_rule c7df8c8389abae15e c333a878e83ea8d96 c4c4db928cc69363a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cbf888bf0e466567a) (by decide) (by decide)

theorem c7bcb334011092782 : Universal (edge c5920c1f4104867f2) 13 :=
  LeafCertificates.relabel c5920c1f4104867f2 c4db1e45658ea882f ([2, 1, 0, 5, 6, 3, 4, 7]).get false (by decide) (by decide) (by exact @c2080e6c5289906f0) (by decide)

theorem s37cap (r t : ℕ) : s37cost r t≤1 := by
  have core : s37coreCost t≤0 := by unfold s37coreCost; omega
  by_cases enough : 7≤r+2*t+1
  · have fallback : max (s37coreCost t) (7-(r+2*t))≤1 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤1) (hb : b≤1) :
        (if q then a else b)≤1 := by split <;> assumption
    unfold s37cost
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

theorem c9124fb91eb951eef : PortOrder.Middle (edge c990bde1729edfa88) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c990bde1729edfa88) c2678ce52dc37ba68 20 8 10 {7}
    [(0,7,false,0), (8,7,true,0), (9,7,true,0), (1,0,true,0), (3,0,true,0), (4,3,false,0), (5,4,true,0), (6,4,true,0), (2,1,false,0), (10,7,true,0), (11,7,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c990bde1729edfa88) (edge c4781a4657d72e7b6) c2678ce52dc37ba68 {7} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cc1f78b27f3b68457 : Universal (edge c3755ddb3152122ab) 11 :=
  combine_pieces c3755ddb3152122ab c7f26bb9220e70106 c25a34282767cbfc0 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @cc307894e7ac733c9) (by decide) (by decide)

def cfca8dc62aa472d9b : Rule (edge cd157e67521088db0) :=
  labelled_rule cd157e67521088db0 c361bcc517ad82eae c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    8 0 (by exact @c78757712177fce46) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ced4296fdec32275f : Rule (edge cd157e67521088db0) :=
  labelled_rule cd157e67521088db0 c4038fb9b25c265fd c74f2fd5e23d30d90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

theorem c922036fe8fc92a70 : Universal (edge c5ea9a8f7d3e4ea07) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c5ea9a8f7d3e4ea07) 24 _ R ht size
  intro U _ R ht size
  exact c7e193bb10aad6565.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c1a64b76cb658579e : Universal (edge c69306e584706a449) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c69306e584706a449) 26 _ R ht size
  intro U _ R ht size
  exact cad767157484ff452.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cb8e8a5dbc017b9da : Universal (edge cb183037b701d486f) 13 :=
  combine_pieces cb183037b701d486f cc4904fb143b6ff8f c7f26bb9220e70106 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4]).get
    8 8 (by exact @cd91ffb8e84a7e3c8) (by exact @ccc703347109a2ab0) (by decide) (by decide)

noncomputable def c394ec5050ef6fe13 : PortOrder.Rule (edge c1cfbe2f68ae274c1) :=
  PortOrder.labelled c1cfbe2f68ae274c1 (PortOrder.four 4 0 9 0) (PortOrder.four 4 0 11 0) (PortOrder.four 13 0 11 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c7cb57a8f2ee1029b c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c7cb57a8f2ee1029b c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c20f17fc173561d2c) (by exact @c7227043c9b76d235))
    cb35126b500aa6c1f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1cfbe2f68ae274c1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c7cb57a8f2ee1029b c506505ea77394bb5) p)) (cb35126b500aa6c1f e.1) (cb35126b500aa6c1f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca9a677ab2725dde1 : Universal (edge c02eb9aa4a745753a) 14 :=
  combine_pieces c02eb9aa4a745753a c784bb2917b8a7609 c7f26bb9220e70106 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5]).get
    10 8 (by exact @cb1e5c96166b7d73b) (by exact @ccc703347109a2ab0) (by decide) (by decide)

noncomputable def c39ecff9a9c298bb3 : PortOrder.Rule (edge c5dfcc525b220da7f) :=
  PortOrder.labelled c5dfcc525b220da7f (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ce14b7c0c249f01b0 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 ce14b7c0c249f01b0 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c9997b72a808d16ad) (by exact @c7227043c9b76d235))
    c09ba9b477092e6fc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5dfcc525b220da7f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 ce14b7c0c249f01b0 c506505ea77394bb5) p)) (c09ba9b477092e6fc e.1) (c09ba9b477092e6fc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2e31337d5fcd0c2f : PortOrder.Rule (edge cb8baf8030c9ee437) :=
  PortOrder.labelled cb8baf8030c9ee437 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c93fa9f550aafe475 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c93fa9f550aafe475 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ceb56d5d8b3147efc) (by exact @c7227043c9b76d235))
    c3139dc8108eab114 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb8baf8030c9ee437.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c93fa9f550aafe475 c506505ea77394bb5) p)) (c3139dc8108eab114 e.1) (c3139dc8108eab114 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c09b381db82407776 : PortOrder.Rule (edge cb8baf8030c9ee437) :=
  PortOrder.labelled cb8baf8030c9ee437 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5389f12589978890 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c5389f12589978890 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c5053b1e30e1ee5d9) (by exact @c7227043c9b76d235))
    c3ae6db941e1ab617 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb8baf8030c9ee437.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5389f12589978890 c506505ea77394bb5) p)) (c3ae6db941e1ab617 e.1) (c3ae6db941e1ab617 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cda821d9cdf1ac381 : PortOrder.Middle (edge c1f778bf5ca77601d) 18 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1f778bf5ca77601d) c8be27efc90b06dc5 18 8 10 {6}
    [(0,6,false,0), (7,6,true,0), (8,6,true,0), (1,0,true,0), (2,0,true,0), (3,2,false,0), (4,3,true,0), (5,3,true,0), (9,6,true,0), (10,6,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1f778bf5ca77601d) (edge c4781a4657d72e7b6) c8be27efc90b06dc5 {6} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4231120b5240f4fe : Universal (edge c8a58a620064a6b0b) 11 :=
  combine_pieces c8a58a620064a6b0b c7f26bb9220e70106 c280c211e29e95727 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ccc703347109a2ab0) (by exact @ce66895e72d07ffb7) (by decide) (by decide)

def c0500001ac4dd38e3 : Rule (edge ce3791dfb46f8b5df) :=
  labelled_rule ce3791dfb46f8b5df c4038fb9b25c265fd c0f42a7bcbba15d71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @ce06499b03ea0ea0d) (by decide) (by decide)

theorem c559aae6914f079d1 : Universal (edge c5a1288ef5df06020) 17 :=
  combine_pieces c5a1288ef5df06020 cace278a55e72c207 c7f26bb9220e70106 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c05e321928f23d297) (by exact @ccc703347109a2ab0) (by decide) (by decide)

theorem cfb45b1f98887956c : PortOrder.Middle (edge cdcb28abe41c350d9) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdcb28abe41c350d9) c0f6370b97894fe6b 29 12 16 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (3,2,true,0), (9,8,true,0), (10,8,true,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (14,11,true,0), (15,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdcb28abe41c350d9) (edge c4781a4657d72e7b6) c0f6370b97894fe6b {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ca3659f7086009ce8 : Universal (edge cffdf83348424a070) 10 :=
  combine_pieces cffdf83348424a070 c27f045482b4c24b2 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 4 (by exact @c76806c73759d4979) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c7aa6740312b4e875 : Rule (edge c8bc0d90556870594) :=
  labelled_rule c8bc0d90556870594 c4038fb9b25c265fd c34ba30f442938e5f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

theorem cfd62fcf76c43818b : PortOrder.Middle (edge cadf4d1451ebbfba3) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cadf4d1451ebbfba3) cdbccbc9a29336aa9 31 12 17 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cadf4d1451ebbfba3) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf4de23833df9a3e5 : PortOrder.Middle (edge c89ac226d75debb27) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c89ac226d75debb27) cf6d1568f002a8136 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c89ac226d75debb27) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c586018a25c1a37bc : PortOrder.Middle (edge c54914fbc4baa5a13) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c54914fbc4baa5a13) c05a36d9339086429 35 15 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (17,3,true,0), (18,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c54914fbc4baa5a13) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6bf1e2867ed3263c : Universal (edge c8b5f15f3ac4751ca) 20 :=
  combine_pieces c8b5f15f3ac4751ca ca4aa61a30b4f6492 ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c8cd20e32bd290da7) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem c5298362fd929fbef : PortOrder.Middle (edge c7a7facdece775dd9) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7a7facdece775dd9) c36bd2ea1caec964c 37 17 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7a7facdece775dd9) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf279aa44d5242fb0 : PortOrder.Middle (edge c44741940bc6effe1) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c44741940bc6effe1) cdbccbc9a29336aa9 31 12 17 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (5,3,true,0), (6,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c44741940bc6effe1) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c719be7855cab0c2c : Universal (edge c10918b4a596ae95a) 18 :=
  combine_pieces c10918b4a596ae95a c02cc14c5c84a82ab ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @cc5ba001de1ffd8c8) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem c6868afe3ae873356 : PortOrder.Middle (edge c24bf7639b17debff) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c24bf7639b17debff) cf6d1568f002a8136 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (6,3,true,0), (17,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c24bf7639b17debff) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c06ef38310f808acf : Universal (edge c793c3396a8458488) 19 :=
  combine_pieces c793c3396a8458488 c1803a6f0073c91be ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c18a9bf808aa180b1) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem ce81c498c18520393 : PortOrder.Middle (edge cb0194c234809349c) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb0194c234809349c) c05a36d9339086429 35 15 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (17,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (18,3,true,0), (16,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb0194c234809349c) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3fb0b5afe852f4c2 : Universal (edge cca49c5675b4d08f4) 20 :=
  combine_pieces cca49c5675b4d08f4 c7588fad7f178b726 ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c746a46b056f6bb43) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem cf0ea3917821fd39c : PortOrder.Middle (edge cc6716df3a29b69b0) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc6716df3a29b69b0) cf6d1568f002a8136 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,true,0), (10,8,true,0), (15,11,true,0), (6,3,true,0), (16,3,false,0), (17,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc6716df3a29b69b0) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4b9255cbb5e1d060 : Universal (edge cf8db6855c4f9470d) 19 :=
  combine_pieces cf8db6855c4f9470d cf0e865b3e17bb82a ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    13 11 (by exact @cf9c49d22b1bf9530) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem s38cap (r t : ℕ) : s38cost r t≤0 := by
  have core : s38coreCost t≤0 := by unfold s38coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s38coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s38cost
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

theorem c352e027a0901ddfe : Universal (edge c0370398792e5046b) 11 :=
  combine_pieces c0370398792e5046b c012b2160a7da218b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @c33c983bf9a8ab20e) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c384d8f10466bcd4c : Universal (edge cb02080fb55e5eb51) 12 :=
  combine_pieces cb02080fb55e5eb51 c0ac9ebeb5919fe52 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    11 4 (by exact @cd5f34d4c1d0dc781) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c3535b99e2948d220 : Universal (edge cdcafe68129452201) 13 :=
  combine_pieces cdcafe68129452201 ce9a9fe1773e586bb c941de98bb01cb108 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @c18e279c6c10ce740) (by decide) (by decide)

noncomputable def c536329cc1b7672a9 : PortOrder.Rule (edge cd89c2dcc67e32504) :=
  PortOrder.labelled cd89c2dcc67e32504 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3b3c7c3bf154c261 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c3b3c7c3bf154c261 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c53a294286700da83) (by exact @c7227043c9b76d235))
    c3e20283ed370671d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd89c2dcc67e32504.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c3b3c7c3bf154c261 c506505ea77394bb5) p)) (c3e20283ed370671d e.1) (c3e20283ed370671d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c01439dd15b49dfe3 : PortOrder.Rule (edge c20b2a541651ff80e) :=
  PortOrder.labelled c20b2a541651ff80e (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cc4d335fda7925c0e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cc4d335fda7925c0e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c4b7d845c3930b02d) (by exact @c7227043c9b76d235))
    c458018ad5005e214 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c20b2a541651ff80e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cc4d335fda7925c0e c506505ea77394bb5) p)) (c458018ad5005e214 e.1) (c458018ad5005e214 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3f6ab4de2153b0ef : Universal (edge c7dcc313dcaf46c7f) 13 :=
  combine_pieces c7dcc313dcaf46c7f c1e05461cb8b3aad5 caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 6 (by exact @cd2492452e96fd7c5) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cb319d5244b306561 : Universal (edge c57601b1c3f25b1a7) 16 :=
  combine_pieces c57601b1c3f25b1a7 cace278a55e72c207 caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 6 (by exact @c05e321928f23d297) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c60ef2b5770ea7ac3 : PortOrder.Middle (edge c80dd656dd0de2710) 40 18 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c80dd656dd0de2710) c7115ccefc9c1e088 40 18 21 {0}
    [(3,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (2,3,false,0), (1,2,true,0), (4,1,false,0), (8,1,false,0), (5,4,false,0), (9,8,true,0), (10,8,true,0), (11,8,true,0), (12,8,true,0), (6,5,true,0), (7,5,true,0), (19,0,true,0), (20,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c80dd656dd0de2710) (edge c4781a4657d72e7b6) c7115ccefc9c1e088 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c42bdcdc8c2be8d6e : Universal (edge cbb81b0b9406bb23c) 10 :=
  combine_pieces cbb81b0b9406bb23c cb073d086e392e54b c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @c57b6c9d4189468ba) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cf6b294c3a8e4eeb7 : PortOrder.Middle (edge cbeac15d2ab78517b) 29 11 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cbeac15d2ab78517b) c866dbe6ff8fedb57 29 11 16 {3}
    [(2,3,false,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cbeac15d2ab78517b) (edge c4781a4657d72e7b6) c866dbe6ff8fedb57 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd0f5570ae0ce007a : Universal (edge cb00aa8a1d377d21b) 12 :=
  combine_pieces cb00aa8a1d377d21b cc531506281b4af44 caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 6 (by exact @cdba02a2d3fcc6a33) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cfd29e912c528258d : Rule (edge cc704fa3caf3e1f15) :=
  labelled_rule cc704fa3caf3e1f15 c506505ea77394bb5 c54ab743c6c2f1e53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cf65c2a50a3752bce) (by decide) (by decide)

theorem c67142e5574d36d01 : PortOrder.Middle (edge cb85ec4e2bd6d6d1c) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb85ec4e2bd6d6d1c) cdbccbc9a29336aa9 31 12 17 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb85ec4e2bd6d6d1c) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c6d502b156d4cd4ca : PortOrder.Middle (edge c594b6a271358187e) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c594b6a271358187e) c5fa71c215114e8e9 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (6,3,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c594b6a271358187e) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9cc8bc34db8b356b : Universal (edge c56ecda93866a6f62) 14 :=
  combine_pieces c56ecda93866a6f62 c34c48e5c53b21761 cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 7 (by exact @c4ce36e91b7f556f8) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def ce46fabde3b775aed : Rule (edge c25f8c332428b7189) :=
  labelled_rule c25f8c332428b7189 c23c160a343dda29e c012b2160a7da218b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c33c983bf9a8ab20e) (by decide) (by decide)

theorem c8f74b7bf6e1adcab : PortOrder.Middle (edge c55daf4f0cf525da7) 35 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c55daf4f0cf525da7) c05a36d9339086429 35 14 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (16,3,true,0), (17,3,true,0), (18,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c55daf4f0cf525da7) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4acb942c7ca1b47e : Universal (edge c007465272cc4e781) 20 :=
  combine_pieces c007465272cc4e781 ca4aa61a30b4f6492 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c8cd20e32bd290da7) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c76c944a92a3887af : Universal (edge c26cf097fb103e210) 15 :=
  combine_pieces c26cf097fb103e210 c96c41e37559dd2b6 cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 7 (by exact @cbc9e560ed3051062) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c4430651b9d25d5d7 : Rule (edge c9d0527cc4234469d) :=
  labelled_rule c9d0527cc4234469d c610b7f39ce6e06a1 c012b2160a7da218b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c33c983bf9a8ab20e) (by decide) (by decide)

theorem ccfb3babff88713a9 : PortOrder.Middle (edge cd2d70e38e0ec4465) 37 15 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd2d70e38e0ec4465) c36bd2ea1caec964c 37 15 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (17,3,true,0), (18,3,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd2d70e38e0ec4465) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4539563bef244ebe : PortOrder.Middle (edge cc5bb15779193c9c5) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc5bb15779193c9c5) c3183eee3eecbfe85 39 17 21 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (18,3,true,0), (19,3,true,0), (20,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc5bb15779193c9c5) (edge c4781a4657d72e7b6) c3183eee3eecbfe85 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7c1d06848813876c : PortOrder.Middle (edge c37b333b5cc4e2777) 41 19 22 := by
  intro R ht deg
  apply ScoreSeed.run (edge c37b333b5cc4e2777) cdf9c99c258a9f830 41 19 22 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,false,0), (10,8,false,0), (19,3,true,0), (20,3,true,0), (21,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c37b333b5cc4e2777) (edge c4781a4657d72e7b6) cdf9c99c258a9f830 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 20 22 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ceead9a8f2cd88d5d : PortOrder.Middle (edge c3adc3a51f5ef20b7) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3adc3a51f5ef20b7) c9e8a894a7f681bd8 31 13 18 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3adc3a51f5ef20b7) (edge c4781a4657d72e7b6) c9e8a894a7f681bd8 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8cc10a43d396a810 : Universal (edge c17d39e61c025874e) 18 :=
  combine_pieces c17d39e61c025874e c02cc14c5c84a82ab ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @cc5ba001de1ffd8c8) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c28740c37b98b2b29 : PortOrder.Middle (edge cf198b25b02367e28) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf198b25b02367e28) ce7bceae58d766e46 33 14 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf198b25b02367e28) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c9feb896bec6a8b39 : Universal (edge c91a9a37b9bad9281) 19 :=
  combine_pieces c91a9a37b9bad9281 c1803a6f0073c91be ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c18a9bf808aa180b1) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem cb78695d5745824d4 : Universal (edge c6b105a416f0039c8) 14 :=
  combine_pieces c6b105a416f0039c8 c16c79a23bb67a484 cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 7 (by exact @c8fd761d728921ebc) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def cc8f5a444f5190c88 : Rule (edge ca997ed49cf92c73f) :=
  labelled_rule ca997ed49cf92c73f c4038fb9b25c265fd c3a7fc0ee7c319d22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c31c0e2efb931046a) (by decide) (by decide)

theorem c9ca1fdefa603e91f : PortOrder.Middle (edge c1adcc1814e0bb7e9) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c1adcc1814e0bb7e9) c5e78268d2efefcd2 35 15 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c1adcc1814e0bb7e9) (edge c4781a4657d72e7b6) c5e78268d2efefcd2 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cae51830c2449e556 : Universal (edge c41c56dc63f3b00b4) 20 :=
  combine_pieces c41c56dc63f3b00b4 c7588fad7f178b726 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c746a46b056f6bb43) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c9604e54548962300 : Universal (edge ca4201dc25b374571) 15 :=
  combine_pieces ca4201dc25b374571 c1e9a23e9944f1979 cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 7 (by exact @cc1895bc35dc55235) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c754beebca1a0ba77 : Rule (edge c81be265d0fb9a0fa) :=
  labelled_rule c81be265d0fb9a0fa c23c160a343dda29e c3a7fc0ee7c319d22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c31c0e2efb931046a) (by decide) (by decide)

theorem c951c011529d53c65 : PortOrder.Middle (edge ca10e7b0edbb31585) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca10e7b0edbb31585) ccd2f6eac22fccee3 37 16 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (19,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca10e7b0edbb31585) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbf8c6eb32c636ef5 : PortOrder.Middle (edge c2686d1a82310797c) 39 17 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2686d1a82310797c) ca567c24ea5331861 39 17 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (19,3,false,0), (20,3,false,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2686d1a82310797c) (edge c4781a4657d72e7b6) ca567c24ea5331861 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cff0adb808647274a : PortOrder.Middle (edge c7b754f1e0708c543) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7b754f1e0708c543) ce7bceae58d766e46 33 14 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (15,11,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7b754f1e0708c543) (edge c4781a4657d72e7b6) ce7bceae58d766e46 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1197f891a0ad6e64 : Universal (edge cb63ca1a3898f636e) 19 :=
  combine_pieces cb63ca1a3898f636e cf0e865b3e17bb82a ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    13 11 (by exact @cf9c49d22b1bf9530) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c5445c62b48a290f3 : Universal (edge ce47ecd68a1f8390c) 10 :=
  combine_pieces ce47ecd68a1f8390c c012b2160a7da218b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    10 2 (by exact @c33c983bf9a8ab20e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c774563c17717dc4b : PortOrder.Middle (edge cc2004a642875c8f3) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc2004a642875c8f3) c05a36d9339086429 35 15 19 {3}
    [(2,3,true,0), (16,3,true,0), (17,3,true,0), (4,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,true,0), (10,8,true,0), (5,3,false,0), (6,3,false,0), (18,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc2004a642875c8f3) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0ab575c2d01745b6 : Universal (edge c3a1aeaaf7bcfc097) 20 :=
  combine_pieces c3a1aeaaf7bcfc097 ccc69094f58b0e629 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @ced92ef259ae94775) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c2e374aef55823dcb : PortOrder.Middle (edge caedfcd7d4a61e114) 37 16 21 := by
  intro R ht deg
  apply ScoreSeed.run (edge caedfcd7d4a61e114) ccd2f6eac22fccee3 37 16 21 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,true,0), (10,8,true,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (18,3,false,0), (19,3,false,0), (15,11,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caedfcd7d4a61e114) (edge c4781a4657d72e7b6) ccd2f6eac22fccee3 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 21 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0b5085b839af3d0a : PortOrder.Middle (edge c7c50a2baee33cb89) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7c50a2baee33cb89) c05a36d9339086429 35 15 19 {3}
    [(2,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,true,0), (10,8,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7c50a2baee33cb89) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c873c5fe70adf1cbd : Universal (edge c37646cda7d8c0b58) 10 :=
  combine_pieces c37646cda7d8c0b58 c012b2160a7da218b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    10 3 (by exact @c33c983bf9a8ab20e) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s39cap (r t : ℕ) : s39cost r t≤0 := by
  have core : s39coreCost t≤0 := by unfold s39coreCost; omega
  by_cases enough : 7≤r+2*t+0
  · have fallback : max (s39coreCost t) (7-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s39cost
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

def cddd5c8ad92fea4b5 : Rule (edge cd9cb057ac5fb72eb) :=
  labelled_rule cd9cb057ac5fb72eb cb5100987efd608fd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @c77f227813bfb9602) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c511de129ab29188b : Rule (edge cd9cb057ac5fb72eb) :=
  labelled_rule cd9cb057ac5fb72eb c4038fb9b25c265fd cb818350f12872577 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def cb38e1a468e860b93 : Rule (edge cbb74eeeff018e29d) :=
  labelled_rule cbb74eeeff018e29d c4038fb9b25c265fd c012b2160a7da218b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c33c983bf9a8ab20e) (by decide) (by decide)

def c4f149ee4918bf7a0 : Rule (edge c89e0580b0babf6bc) :=
  labelled_rule c89e0580b0babf6bc c4038fb9b25c265fd c0ac9ebeb5919fe52 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @cd5f34d4c1d0dc781) (by decide) (by decide)

theorem cdb4f5b7daf50adfb : PortOrder.Middle (edge cf23945dc5d8d76c5) 28 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf23945dc5d8d76c5) c18ae735e395f6614 28 12 15 {0}
    [(3,0,true,0), (13,0,true,0), (2,3,false,0), (1,2,true,0), (4,1,false,0), (8,1,false,0), (5,4,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (6,5,true,0), (7,5,true,0), (12,8,false,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf23945dc5d8d76c5) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c18b8debaa39fdb3d : Universal (edge c07e655325636667d) 16 :=
  combine_pieces c07e655325636667d cc4904fb143b6ff8f cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4]).get
    8 11 (by exact @cd91ffb8e84a7e3c8) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem ca9a86f182ef7d4cf : PortOrder.Middle (edge c6b820b368977436c) 30 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c6b820b368977436c) c28ee27672f087794 30 13 17 {0}
    [(3,0,true,0), (13,0,true,0), (2,3,false,0), (1,2,true,0), (4,1,false,0), (8,1,false,0), (5,4,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (6,5,true,0), (7,5,true,0), (14,0,true,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c6b820b368977436c) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfe740059fafa33de : Universal (edge c8f3a03dbbd685f5f) 17 :=
  combine_pieces c8f3a03dbbd685f5f c784bb2917b8a7609 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @cb1e5c96166b7d73b) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c1bbc71b235e7adc7 : PortOrder.Middle (edge c3d0664fe1e8e18ab) 32 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3d0664fe1e8e18ab) c35af190439e57325 32 14 19 {0}
    [(3,0,true,0), (13,0,true,0), (14,0,true,0), (2,3,false,0), (1,2,true,0), (4,1,false,0), (8,1,false,0), (5,4,false,0), (9,8,false,0), (10,8,false,0), (11,8,false,0), (12,8,false,0), (6,5,true,0), (7,5,true,0), (15,0,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3d0664fe1e8e18ab) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0a03e23cb6331841 : Universal (edge c59874480bd7fcd75) 18 :=
  combine_pieces c59874480bd7fcd75 c1e05461cb8b3aad5 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @cd2492452e96fd7c5) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c28fe4c45faec73df : Universal (edge c358fd282ebf20643) 12 :=
  combine_pieces c358fd282ebf20643 cd94353972522695a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 2 (by exact @cba2842b6c4153e2c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cff68371bae9a1648 : Rule (edge c96ff58407d940e54) :=
  labelled_rule c96ff58407d940e54 c4038fb9b25c265fd cb073d086e392e54b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c57b6c9d4189468ba) (by decide) (by decide)

theorem cfd2aa76a84aac651 : PortOrder.Middle (edge cdba67eec6284c51c) 29 12 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cdba67eec6284c51c) c0f6370b97894fe6b 29 12 16 {11}
    [(0,11,false,0), (12,11,true,0), (13,11,true,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,true,0), (3,2,true,0), (9,8,false,0), (10,8,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (14,11,true,0), (15,11,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cdba67eec6284c51c) (edge c4781a4657d72e7b6) c0f6370b97894fe6b {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cfdde02954f10304a : PortOrder.Middle (edge cc52e165e1607c7bf) 31 12 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc52e165e1607c7bf) cdbccbc9a29336aa9 31 12 17 {3}
    [(2,3,false,0), (4,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (6,3,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc52e165e1607c7bf) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf6f7af3af6a01d32 : PortOrder.Middle (edge ccfda462111fbc5c2) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccfda462111fbc5c2) cf6d1568f002a8136 33 13 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,false,0), (10,8,false,0), (6,3,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccfda462111fbc5c2) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c39e1cd6ce27563e9 : PortOrder.Middle (edge cd06f0c44d88ed1b9) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd06f0c44d88ed1b9) c05a36d9339086429 35 15 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,false,0), (10,8,false,0), (15,11,true,0), (17,3,true,0), (18,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd06f0c44d88ed1b9) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c60ca1d5076fe6bcf : Universal (edge cd801021340a390ea) 20 :=
  combine_pieces cd801021340a390ea ca4aa61a30b4f6492 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c8cd20e32bd290da7) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c17df15b186e32678 : PortOrder.Middle (edge cfc2ab26bd0918d96) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge cfc2ab26bd0918d96) c36bd2ea1caec964c 37 17 20 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,true,0), (13,11,true,0), (9,8,false,0), (10,8,false,0), (14,11,true,0), (15,11,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cfc2ab26bd0918d96) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem caa4df3be9dfa28fb : PortOrder.Middle (edge c30ee9caa9d5b69c0) 31 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c30ee9caa9d5b69c0) cfaf2d9bf7de09a36 31 13 18 {8}
    [(7,8,true,0), (0,7,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (3,2,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (9,8,true,0), (10,8,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c30ee9caa9d5b69c0) (edge c4781a4657d72e7b6) cfaf2d9bf7de09a36 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c438172ada27d8fb8 : Universal (edge c764e60e81e8b8fe4) 18 :=
  combine_pieces c764e60e81e8b8fe4 c02cc14c5c84a82ab cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @cc5ba001de1ffd8c8) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c85d73512e87f2b18 : PortOrder.Middle (edge caac4a31179d277f5) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge caac4a31179d277f5) c24dc4d0604d098d2 33 14 19 {8}
    [(7,8,true,0), (0,7,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (3,2,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (9,8,true,0), (10,8,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge caac4a31179d277f5) (edge c4781a4657d72e7b6) c24dc4d0604d098d2 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c2419a22ffa961b08 : Universal (edge cfe9366bcf034722d) 19 :=
  combine_pieces cfe9366bcf034722d c1803a6f0073c91be cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c18a9bf808aa180b1) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c2888c6ebee687979 : PortOrder.Middle (edge c9a838b79ae616358) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9a838b79ae616358) c18e596bb30af1acf 35 15 19 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (3,2,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (10,8,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9a838b79ae616358) (edge c4781a4657d72e7b6) c18e596bb30af1acf {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c48bbd3f8816c0d9c : Universal (edge c4769fad1feb54d45) 20 :=
  combine_pieces c4769fad1feb54d45 c7588fad7f178b726 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 11 (by exact @c746a46b056f6bb43) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem c2f4acee05747399f : PortOrder.Middle (edge c295c8aa767693dbe) 33 14 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c295c8aa767693dbe) c24dc4d0604d098d2 33 14 19 {8}
    [(7,8,true,0), (9,8,true,0), (0,7,true,0), (1,0,false,0), (11,0,false,0), (2,1,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (3,2,false,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (10,8,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c295c8aa767693dbe) (edge c4781a4657d72e7b6) c24dc4d0604d098d2 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c452da2198e46c408 : Universal (edge c2e08e1a70d938f1a) 19 :=
  combine_pieces c2e08e1a70d938f1a cf0e865b3e17bb82a cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    13 11 (by exact @cf9c49d22b1bf9530) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem s40cap (r t : ℕ) : s40cost r t≤0 := by
  have core : s40coreCost t≤0 := by unfold s40coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s40coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s40cost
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

theorem c5c669713686bda9e : PortOrder.Middle (edge c9e9b3c9ef6463a41) 20 9 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge c9e9b3c9ef6463a41) c132dc13362f88822 20 9 10 {4}
    [(3,4,false,0), (0,3,false,0), (1,0,true,0), (7,0,true,0), (2,1,false,0), (8,7,false,0), (9,7,false,0), (10,7,false,0), (11,7,false,0), (5,4,true,0), (6,4,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c9e9b3c9ef6463a41) (edge c4781a4657d72e7b6) c132dc13362f88822 {4} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1cd61c55a49e509b : Universal (edge c39d7fcd1aab77e11) 11 :=
  combine_pieces c39d7fcd1aab77e11 ce9a9fe1773e586bb c034e81624713aca2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 6 (by exact @ce3ccd51c0f0b29af) (by exact @ce49700d146c38565) (by decide) (by decide)

theorem ca87b4882fb00d3cb : Universal (edge c5b3b28f5bd143b0f) 11 :=
  combine_pieces c5b3b28f5bd143b0f c0c8116f4b9446996 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @cf389a4a46425af73) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c4716485e5eae85a2 : Rule (edge c6f255d8c9027dbed) :=
  labelled_rule c6f255d8c9027dbed c506505ea77394bb5 c595de25b906ffd25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c597c45ced89755ef) (by decide) (by decide)

def c390f5ea73e1714cb : Rule (edge c6f255d8c9027dbed) :=
  labelled_rule c6f255d8c9027dbed ca62d18ca48b3dfa8 ca1adcf5dbbb80729 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 4 (by exact @c0438b30a0b68fe7b) (by exact @c8fc986954c18070c) (by decide) (by decide)

theorem cf515499be5b51687 : Universal (edge c09e6d349497ef575) 8 :=
  combine_pieces c09e6d349497ef575 c3f6352820471d48b cdd5881fd001302d5 ([.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 2, .inl 3, .inr 3]).get
    5 4 (by exact @cd861718e78dd3fa6) (by exact @c5fe6a33b1b97a62c) (by decide) (by decide)

theorem c304709cba856f1a3 : Universal (edge cfa07bfd87acd7bbf) 10 :=
  combine_pieces cfa07bfd87acd7bbf cc4904fb143b6ff8f c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4]).get
    8 5 (by exact @cd91ffb8e84a7e3c8) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem c6ead0ae2929a51c2 : Universal (edge c71affc2d9ebc530c) 11 :=
  combine_pieces c71affc2d9ebc530c c784bb2917b8a7609 c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5]).get
    10 5 (by exact @cb1e5c96166b7d73b) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem cbdb7a33a1a2e0b55 : Universal (edge cda25ec7e16fb1d01) 12 :=
  combine_pieces cda25ec7e16fb1d01 c1e05461cb8b3aad5 c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 5 (by exact @cd2492452e96fd7c5) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem c0865c92a0aac52f6 : Universal (edge c12ecc6467095f8e4) 16 :=
  combine_pieces c12ecc6467095f8e4 cace278a55e72c207 c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 5 (by exact @c05e321928f23d297) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

theorem cca4631855ac2d5b4 : PortOrder.Middle (edge c2e2781613243a802) 18 8 9 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2e2781613243a802) c27066da32f8034d3 18 8 9 {3}
    [(2,3,false,0), (0,2,false,0), (1,0,true,0), (6,0,true,0), (7,6,false,0), (8,6,false,0), (9,6,false,0), (10,6,false,0), (4,3,true,0), (5,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2e2781613243a802) (edge c4781a4657d72e7b6) c27066da32f8034d3 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 9 9 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c4f03542e87e5cbf0 : Rule (edge cdf7903c96a3377e2) :=
  labelled_rule cdf7903c96a3377e2 c28acfe308621d145 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c0812bfa450affebf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce8099ae554633152 : Rule (edge c799c2a9c2039b151) :=
  labelled_rule c799c2a9c2039b151 c506505ea77394bb5 c2067a12f59fcee88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4)]).get
    0 5 (by exact @c7227043c9b76d235) (by exact @cb0b175a102fe310f) (by decide) (by decide)

def ca351a5d2ed17de0d : Rule (edge c799c2a9c2039b151) :=
  labelled_rule c799c2a9c2039b151 c318e866e782d32cc ca62d18ca48b3dfa8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1]).get
    2 4 (by exact @cdc2b1b079392c4a9) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cd5ebffd1b6ce41a4 : PortOrder.Middle (edge c0ce9b6065f113711) 29 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0ce9b6065f113711) c866dbe6ff8fedb57 29 13 15 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,true,0), (10,8,true,0), (6,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0ce9b6065f113711) (edge c4781a4657d72e7b6) c866dbe6ff8fedb57 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cefe5c76bdd2e48f2 : Universal (edge cf5354596615ce5ba) 11 :=
  combine_pieces cf5354596615ce5ba cc531506281b4af44 c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 5 (by exact @cdba02a2d3fcc6a33) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

def c5632244a39806578 : Rule (edge cf7577fc022894bd8) :=
  labelled_rule cf7577fc022894bd8 c506505ea77394bb5 c47c2d2febe6c0128 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c4e0935358eecc48e) (by decide) (by decide)

def cd1717faf2c3af44c : Rule (edge cf7577fc022894bd8) :=
  labelled_rule cf7577fc022894bd8 c333a878e83ea8d96 c0c8116f4b9446996 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @cf389a4a46425af73) (by decide) (by decide)

theorem c84f7dcf42215f9d5 : PortOrder.Middle (edge cec989a2ba74f3943) 31 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cec989a2ba74f3943) cdbccbc9a29336aa9 31 14 15 {3}
    [(2,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (16,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cec989a2ba74f3943) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ceebead7f13d30769 : Universal (edge c843e2178a7bbc7de) 12 :=
  combine_pieces c843e2178a7bbc7de c27f045482b4c24b2 c780957433c58d711 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5]).get
    9 6 (by exact @c76806c73759d4979) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def ca086fe1fc7ff1f8b : Rule (edge c5bf094dd8bfd1530) :=
  labelled_rule c5bf094dd8bfd1530 c4038fb9b25c265fd c0c8116f4b9446996 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @cf389a4a46425af73) (by decide) (by decide)

theorem c25e5651b1579c1f6 : PortOrder.Middle (edge c274e674ee1af21d4) 33 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c274e674ee1af21d4) cf6d1568f002a8136 33 13 17 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (9,8,true,0), (10,8,true,0), (15,11,false,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c274e674ee1af21d4) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c59025bebe8dc364a : PortOrder.Middle (edge c7124ec7953ca1e8d) 17 7 8 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7124ec7953ca1e8d) cf28711afa33be28f 17 7 8 {5}
    [(0,5,true,0), (6,5,true,0), (7,5,true,0), (8,5,true,0), (9,5,true,0), (1,0,false,0), (2,1,false,0), (3,2,false,0), (4,2,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7124ec7953ca1e8d) (edge c4781a4657d72e7b6) cf28711afa33be28f {5} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 8 8 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cd91f10ce27d1304f : Rule (edge c7124ec7953ca1e8d) :=
  labelled_rule c7124ec7953ca1e8d c506505ea77394bb5 c2c314f7b3153c130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cd0a12fa68bfb5cd1) (by decide) (by decide)

def c91fd1e2f637d3694 : Rule (edge c7124ec7953ca1e8d) :=
  labelled_rule c7124ec7953ca1e8d ce8b8f243e7738b8b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c12c7081d01176b5b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7a2a9e5ac076fb90 : PortOrder.Middle (edge c2ccfe09a2c78f2ef) 35 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2ccfe09a2c78f2ef) c05a36d9339086429 35 15 18 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,true,0), (10,8,true,0), (17,3,true,0), (18,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2ccfe09a2c78f2ef) (edge c4781a4657d72e7b6) c05a36d9339086429 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb02144901e06f741 : Universal (edge cce1da5adb9e955d1) 19 :=
  combine_pieces cce1da5adb9e955d1 ca4aa61a30b4f6492 ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @c8cd20e32bd290da7) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem cc42ded8e9bbba034 : PortOrder.Middle (edge ccc17776f0d47babe) 37 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge ccc17776f0d47babe) c36bd2ea1caec964c 37 17 19 {3}
    [(2,3,false,0), (4,3,true,0), (5,3,true,0), (6,3,true,0), (16,3,true,0), (17,3,true,0), (18,3,true,0), (1,2,true,0), (0,1,false,0), (7,0,true,0), (11,0,true,0), (8,7,true,0), (12,11,false,0), (13,11,false,0), (14,11,false,0), (15,11,false,0), (9,8,true,0), (10,8,true,0), (19,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ccc17776f0d47babe) (edge c4781a4657d72e7b6) c36bd2ea1caec964c {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c359445f3f30c87a1 : PortOrder.Middle (edge c042b56194fa76b97) 31 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c042b56194fa76b97) cdbccbc9a29336aa9 31 14 15 {3}
    [(2,3,true,0), (16,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (15,11,true,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c042b56194fa76b97) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c682204822f707709 : Universal (edge c8e97f942233fd057) 8 :=
  combine_pieces c8e97f942233fd057 c0c8116f4b9446996 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    8 1 (by exact @cf389a4a46425af73) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c15891c487927c168 : Rule (edge c2b44bf1151dd8f79) :=
  labelled_rule c2b44bf1151dd8f79 c506505ea77394bb5 cdfa25b90eaed10a1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c27ddb57d348ce8ec) (by decide) (by decide)

theorem c37c56364af9e8c08 : Universal (edge c8de3c7aeb8c7264b) 17 :=
  combine_pieces c8de3c7aeb8c7264b c02cc14c5c84a82ab ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 10 (by exact @cc5ba001de1ffd8c8) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem ca50bc5189fc6f337 : PortOrder.Middle (edge cb49cd43966169922) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cb49cd43966169922) ce034d7de4b96c213 33 15 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (14,11,true,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cb49cd43966169922) (edge c4781a4657d72e7b6) ce034d7de4b96c213 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem ce3f4c833e1b16ec1 : Universal (edge caae68fb6f26b8625) 18 :=
  combine_pieces caae68fb6f26b8625 c1803a6f0073c91be ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 10 (by exact @c18a9bf808aa180b1) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem cb41dab1cbebea52b : PortOrder.Middle (edge c47f1965202715c84) 35 16 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c47f1965202715c84) c5e78268d2efefcd2 35 16 19 {11}
    [(0,11,true,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (1,0,false,0), (7,0,false,0), (2,1,true,0), (8,7,false,0), (3,2,false,0), (9,8,false,0), (10,8,false,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (17,3,false,0), (18,3,false,0), (15,11,true,0), (16,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c47f1965202715c84) (edge c4781a4657d72e7b6) c5e78268d2efefcd2 {11} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c71f015cc8512bc27 : Universal (edge c439aaaefd103857e) 19 :=
  combine_pieces c439aaaefd103857e c7588fad7f178b726 ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8]).get
    14 10 (by exact @c746a46b056f6bb43) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem c2926e2bb035d21c4 : PortOrder.Middle (edge c298dd55036145811) 33 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge c298dd55036145811) cf6d1568f002a8136 33 15 19 {3}
    [(2,3,true,0), (4,3,false,0), (5,3,false,0), (6,3,false,0), (1,2,false,0), (0,1,true,0), (7,0,false,0), (11,0,false,0), (8,7,false,0), (12,11,true,0), (13,11,true,0), (14,11,true,0), (9,8,false,0), (10,8,false,0), (15,11,true,0), (16,3,true,0), (17,3,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c298dd55036145811) (edge c4781a4657d72e7b6) cf6d1568f002a8136 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cba1a76d45a663bea : Universal (edge c24ec3b48da5555b2) 18 :=
  combine_pieces c24ec3b48da5555b2 cf0e865b3e17bb82a ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    13 10 (by exact @cf9c49d22b1bf9530) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem s41cap (r t : ℕ) : s41cost r t≤0 := by
  have core : s41coreCost t≤0 := by unfold s41coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s41coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s41cost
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

def c06b26002c2a93a87 : Rule (edge c2b53120efbd7aed7) :=
  labelled_rule c2b53120efbd7aed7 ce184b2d5dc92059c cf6e31052a120d75e ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1)]).get
    3 2 (by exact @c0b9f34a2f0e45f5f) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c70ff647fbcd4c797 : Rule (edge c2b53120efbd7aed7) :=
  labelled_rule c2b53120efbd7aed7 c4781a4657d72e7b6 c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3)]).get
    1 4 (by exact @cd06fbaed28e3fe49) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem cdf971e59010b354f : Universal (edge c03b792fb54f99afa) 13 :=
  combine_pieces c03b792fb54f99afa cae1a3bbdcfafa9cb ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @c862e26e5eb956ad3) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def cc5cb17c6a42efacb : Rule (edge c0b59bc8fe857233a) :=
  labelled_rule c0b59bc8fe857233a c3f6352820471d48b c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6)]).get
    5 10 (by exact @cd861718e78dd3fa6) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem c6a7470237672a74f : Universal (edge cce6c214f9be77f04) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cce6c214f9be77f04) 24 _ R ht size
  intro U _ R ht size
  exact ca6070c5fff1450fd.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c5247c0230b1ba959 : Universal (edge cb158cdb2caa8dd6b) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge cb158cdb2caa8dd6b) 26 _ R ht size
  intro U _ R ht size
  exact cf60d51f8071b2e21.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem c9f34cbf51ec07de2 : PortOrder.Middle (edge c8dd11ba22e8fda82) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c8dd11ba22e8fda82) c18ae735e395f6614 28 13 15 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (10,9,false,0), (11,9,false,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c8dd11ba22e8fda82) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cea81fd4dff9b737c : Universal (edge cda6eb0b09a63f0ab) 15 :=
  combine_pieces cda6eb0b09a63f0ab c3e2c7fa60d5aaeb4 c38e4f5e8293cd484 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3]).get
    6 11 (by exact @c446cc96bbc4b7064) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

theorem caad2e62727bf0e02 : Universal (edge c2c4e8172f1c0c31e) 9 :=
  combine_pieces c2c4e8172f1c0c31e cae1a3bbdcfafa9cb c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    9 2 (by exact @c862e26e5eb956ad3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c91dec27ac26b6f64 : Rule (edge c0f1d05eb4b4b5244) :=
  labelled_rule c0f1d05eb4b4b5244 c3f6352820471d48b cca39c7de4ad11676 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 7 (by exact @cd861718e78dd3fa6) (by exact @c841a34b35e76a201) (by decide) (by decide)

theorem c9e06f155e8cdf25e : PortOrder.Middle (edge c529d5f621b76d76c) 30 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c529d5f621b76d76c) c28ee27672f087794 30 14 15 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,true,0), (9,8,false,0), (5,4,false,0), (6,4,false,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c529d5f621b76d76c) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c7fa82ee7ff2794d2 : Universal (edge c854ace0f606ea32e) 16 :=
  combine_pieces c854ace0f606ea32e ce9a9fe1773e586bb c38e4f5e8293cd484 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @ce3ccd51c0f0b29af) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

theorem c619b00752c6f4343 : Universal (edge c4a9393da900be820) 10 :=
  combine_pieces c4a9393da900be820 cae1a3bbdcfafa9cb c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    9 3 (by exact @c862e26e5eb956ad3) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce6ed76b4f562e085 : Rule (edge cc8529362840c2b67) :=
  labelled_rule cc8529362840c2b67 c3e2c7fa60d5aaeb4 c0eaa6a09a6905406 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c446cc96bbc4b7064) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def c37b55352f479ffdf : Rule (edge c4309eb68c944f112) :=
  labelled_rule c4309eb68c944f112 c3e2c7fa60d5aaeb4 c99e2fdd448761175 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c446cc96bbc4b7064) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem c0887873c0f8849bb : Universal (edge c7714ddb3da39782a) 11 :=
  combine_pieces c7714ddb3da39782a cae1a3bbdcfafa9cb c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3]).get
    9 4 (by exact @c862e26e5eb956ad3) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c2bd9e9fd412c1851 : Rule (edge cc8792e6c04424349) :=
  labelled_rule cc8792e6c04424349 ce9a9fe1773e586bb c0eaa6a09a6905406 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @ce3ccd51c0f0b29af) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

theorem c9c840e52672f0688 : Universal (edge c2c500ea4e69ad331) 11 :=
  combine_pieces c2c500ea4e69ad331 ca7041f2c8a3cbc40 c0eaa6a09a6905406 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    6 7 (by exact @c7ef576e8d13563da) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def c872738bd2220ab08 : Rule (edge c39efeaa98b4e0e9f) :=
  labelled_rule c39efeaa98b4e0e9f c3f6352820471d48b c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 8 (by exact @cd861718e78dd3fa6) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem c2258be19a09e0d86 : PortOrder.Middle (edge cad559ff14c713156) 29 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge cad559ff14c713156) c8d4aa22e0a24a807 29 13 15 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,false,0), (8,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,true,0), (10,8,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cad559ff14c713156) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c84c6fbe0af2e2537 : Universal (edge cd999185090900ef6) 16 :=
  combine_pieces cd999185090900ef6 c2ccf8d9a4f042fd1 cfbbb6da0e3949314 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    7 11 (by exact @c5a4e2cacbd740d04) (by exact @ca9f126e8a8c7de1b) (by decide) (by decide)

def ceeb8b06f15a4af30 : Rule (edge c74198370ca6f1952) :=
  labelled_rule c74198370ca6f1952 ce184b2d5dc92059c cc7fecc34dec86e67 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @c0b9f34a2f0e45f5f) (by exact @c57cd45e897afaf52) (by decide) (by decide)

def c1595d3eaf902e671 : Rule (edge c74198370ca6f1952) :=
  labelled_rule c74198370ca6f1952 cf6e31052a120d75e c2067a12f59fcee88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @c7a9b827b73cf5980) (by exact @cb0b175a102fe310f) (by decide) (by decide)

def ca3e69941479606dc : Rule (edge c74198370ca6f1952) :=
  labelled_rule c74198370ca6f1952 c4781a4657d72e7b6 c0345d5e6034a0fd3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @cd06fbaed28e3fe49) (by exact @ce34f4360bdf75824) (by decide) (by decide)

def c15b29ba39aa894ab : Rule (edge c9d600f894d57c86a) :=
  labelled_rule c9d600f894d57c86a ce184b2d5dc92059c ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2)]).get
    3 3 (by exact @c0b9f34a2f0e45f5f) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c8ebe46e7b1566a1d : Rule (edge c9d600f894d57c86a) :=
  labelled_rule c9d600f894d57c86a cf6e31052a120d75e ce00b8c25ce2a9375 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3)]).get
    2 4 (by exact @c7a9b827b73cf5980) (by exact @c52f97a4ba18699df) (by decide) (by decide)

def c792aad408a08ee91 : Rule (edge c9d600f894d57c86a) :=
  labelled_rule c9d600f894d57c86a c4781a4657d72e7b6 cbbdbb9dc3ed2610b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4)]).get
    1 5 (by exact @cd06fbaed28e3fe49) (by exact @c852c09fa04a2dcfb) (by decide) (by decide)

def c9838fc3a237f0f43 : Rule (edge c0138dd6f6e593a7e) :=
  labelled_rule c0138dd6f6e593a7e ce184b2d5dc92059c c780957433c58d711 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 6 (by exact @c0b9f34a2f0e45f5f) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def c06c9d81b8a7e1db3 : Rule (edge c0138dd6f6e593a7e) :=
  labelled_rule c0138dd6f6e593a7e ca62d18ca48b3dfa8 c10aa6f708cf58151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @c97c2f55ba95d6848) (by decide) (by decide)

def c270e8cd6e784ff70 : Rule (edge ca06b6e6126e7fed3) :=
  labelled_rule ca06b6e6126e7fed3 c3f6352820471d48b c780957433c58d711 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    5 6 (by exact @cd861718e78dd3fa6) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def c566205d1d50e71f4 : Rule (edge ca06b6e6126e7fed3) :=
  labelled_rule ca06b6e6126e7fed3 ca62d18ca48b3dfa8 c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    4 7 (by exact @c0438b30a0b68fe7b) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def ccf21a87dc9069ab4 : Rule (edge cdd068db4a9e52c49) :=
  labelled_rule cdd068db4a9e52c49 c3f6352820471d48b cbcdbc32905eeba56 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    5 8 (by exact @cd861718e78dd3fa6) (by exact @c9ead967d090b4657) (by decide) (by decide)

def ce85dccc333d42baf : Rule (edge cdd068db4a9e52c49) :=
  labelled_rule cdd068db4a9e52c49 c39922b1b82fd3bdd c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 7 (by exact @c066a270a282d42d0) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def c93c8cd59b64c12b2 : Rule (edge cdd068db4a9e52c49) :=
  labelled_rule cdd068db4a9e52c49 c333a878e83ea8d96 cae1a3bbdcfafa9cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c862e26e5eb956ad3) (by decide) (by decide)

theorem c5fd3cbe875b839ce : Universal (edge c6ab0015bd0a80c81) 12 :=
  combine_pieces c6ab0015bd0a80c81 cbcdbc32905eeba56 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    8 6 (by exact @c9ead967d090b4657) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c724fe930f37c879b : Rule (edge ce2f766f3965de638) :=
  labelled_rule ce2f766f3965de638 c39922b1b82fd3bdd c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    6 8 (by exact @c066a270a282d42d0) (by exact @ca167a33c1f4df910) (by decide) (by decide)

def c09da85e6a38bb096 : Rule (edge ce2f766f3965de638) :=
  labelled_rule ce2f766f3965de638 c333a878e83ea8d96 c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem cee90f67d1dbbebe9 : PortOrder.Middle (edge c3ced39baa63b33c1) 31 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3ced39baa63b33c1) c867746e526138f54 31 14 15 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3ced39baa63b33c1) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cd8ca3d202c35dc6d : Universal (edge c05497c198a00c530) 17 :=
  combine_pieces c05497c198a00c530 c27f045482b4c24b2 c38e4f5e8293cd484 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 11 (by exact @c76806c73759d4979) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

def cf66fb986d11d6b00 : Rule (edge caf1eff80f7cefc7c) :=
  labelled_rule caf1eff80f7cefc7c c4038fb9b25c265fd cae1a3bbdcfafa9cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c862e26e5eb956ad3) (by decide) (by decide)

def c6f58968a7995d4e8 : Rule (edge c3782915105e7e428) :=
  labelled_rule c3782915105e7e428 c4038fb9b25c265fd c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 4 (by exact @cc08c759421f57f75) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c15d4bf18a5d47868 : Rule (edge c3782915105e7e428) :=
  labelled_rule c3782915105e7e428 c55ad0d5b32c42138 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    9 0 (by exact @c9d518996eb24d183) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9d4e46aea3b690ae : Rule (edge c3782915105e7e428) :=
  labelled_rule c3782915105e7e428 c7f26bb9220e70106 ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 3 (by exact @ccc703347109a2ab0) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c4eb6f7a15a790175 : Rule (edge caf1eff80f7cefc7c) :=
  labelled_rule caf1eff80f7cefc7c c7f26bb9220e70106 c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @ccc703347109a2ab0) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

theorem cc3b909a1e5bebe02 : Universal (edge cf343a7a71494b4b7) 13 :=
  combine_pieces cf343a7a71494b4b7 c34c48e5c53b21761 c780957433c58d711 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @c4ce36e91b7f556f8) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

theorem c2f3395b5a753a47d : Universal (edge c2e9bd6e971b3f64f) 19 :=
  combine_pieces c2e9bd6e971b3f64f c96c41e37559dd2b6 c38e4f5e8293cd484 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 11 (by exact @cbc9e560ed3051062) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

theorem c6ec52145f52eca88 : PortOrder.Middle (edge ca5c5827e62772986) 31 14 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca5c5827e62772986) c867746e526138f54 31 14 15 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (5,3,false,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca5c5827e62772986) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1ba4a77a122e6477 : Universal (edge c5ce07f25c32272f6) 17 :=
  combine_pieces c5ce07f25c32272f6 c65e7cadb0bbe655b c38e4f5e8293cd484 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 11 (by exact @c1efcd1d7c2819c67) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

theorem c2ab59dd19dccb297 : Universal (edge cc3ffb705c68eb4eb) 9 :=
  combine_pieces cc3ffb705c68eb4eb cae1a3bbdcfafa9cb c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    9 1 (by exact @c862e26e5eb956ad3) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c9cd85beeb5ab06c9 : Rule (edge c220e8ad0bc780338) :=
  labelled_rule c220e8ad0bc780338 c2be3f1fb4d0a7a48 c10aa6f708cf58151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @c47e197cd5002476d) (by exact @c97c2f55ba95d6848) (by decide) (by decide)

def c98a38354885196f7 : Rule (edge ce292d54dc114991a) :=
  labelled_rule ce292d54dc114991a ce184b2d5dc92059c cb8aff8ea3637e1fe ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    3 5 (by exact @c0b9f34a2f0e45f5f) (by exact @c6bd4746d9c01b7a4) (by decide) (by decide)

def c7f23d66358415adc : Rule (edge c386e92ceb651f8fa) :=
  labelled_rule c386e92ceb651f8fa cf6e31052a120d75e cb8aff8ea3637e1fe ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @c7a9b827b73cf5980) (by exact @c6bd4746d9c01b7a4) (by decide) (by decide)

def c67e1a49ef259cc41 : Rule (edge c386e92ceb651f8fa) :=
  labelled_rule c386e92ceb651f8fa c4781a4657d72e7b6 ca0d771b68b573599 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @cec0458eb2b9b73f9) (by decide) (by decide)

def cbb3c864fdeb38237 : Rule (edge c386e92ceb651f8fa) :=
  labelled_rule c386e92ceb651f8fa c0559f0fc123a0f0c cc7fecc34dec86e67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 4 (by exact @c8a7edd375b315016) (by exact @c57cd45e897afaf52) (by decide) (by decide)

def c70cd5a5ded5efcbe : Rule (edge c6913c19c9a9957fa) :=
  labelled_rule c6913c19c9a9957fa cab09b8411fb99fe2 c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @c30a81c0e10b8ef08) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def c7ce8775537a701c4 : Rule (edge c18811aacbb4254e5) :=
  labelled_rule c18811aacbb4254e5 c333a878e83ea8d96 c676a08db7526f78d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4)]).get
    3 5 (by exact @c23283b870e88006f) (by exact @c25a020e1a41ffef7) (by decide) (by decide)

def c8d20f34016151ff4 : Rule (edge c18811aacbb4254e5) :=
  labelled_rule c18811aacbb4254e5 c4781a4657d72e7b6 c42e61edf586c36ee ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @c11ab24de65d1e436) (by decide) (by decide)

theorem c8c7fda72b092e791 : Universal (edge c54423da265e3eada) 13 :=
  combine_pieces c54423da265e3eada c16c79a23bb67a484 c780957433c58d711 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @c8fd761d728921ebc) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

theorem caf0cc8e0b90454d7 : Universal (edge c80c23fcdda990f2c) 19 :=
  combine_pieces c80c23fcdda990f2c c1e9a23e9944f1979 c38e4f5e8293cd484 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 11 (by exact @cc1895bc35dc55235) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

theorem s42cap (r t : ℕ) : s42cost r t≤0 := by
  have core : s42coreCost t≤0 := by unfold s42coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s42coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s42cost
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

theorem c81b39d718a2f6db1 : PortOrder.Middle (edge cd8b15d67df29f080) 20 8 10 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd8b15d67df29f080) c02926a4146d25537 20 8 10 {8}
    [(7,8,false,0), (6,7,false,0), (0,6,false,0), (1,0,true,0), (11,0,true,0), (2,1,false,0), (3,2,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd8b15d67df29f080) (edge c4781a4657d72e7b6) c02926a4146d25537 {8} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 10 10 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cec3ed15b36a5cf9f : Universal (edge cd54c6dbfdebf63b3) 11 :=
  combine_pieces cd54c6dbfdebf63b3 c34528b204d6d708e cbb696de254fde034 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    8 6 (by exact @ccd00be39ba661236) (by exact @ce401ffb7ae136b53) (by decide) (by decide)

theorem c2f53c3349e9ba537 : Universal (edge c8974e957b1f102b9) 8 :=
  combine_pieces c8974e957b1f102b9 c780957433c58d711 c5e0879868d54599a ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 2]).get
    6 3 (by exact @cc342ca3d2da65c41) (by exact @c2938e228a1d0fad0) (by decide) (by decide)

def c999b939930eb5529 : Rule (edge c8c55c3c6667d93e5) :=
  labelled_rule c8c55c3c6667d93e5 c3f6352820471d48b cb818350f12872577 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3)]).get
    5 4 (by exact @cd861718e78dd3fa6) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c72c0aa70e2e41748 : Rule (edge c7d95745049fb432f) :=
  labelled_rule c7d95745049fb432f c353b3d79c8d7aee9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c4b26985d28897a4f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6efe9f14f376f4f1 : Rule (edge ceb002137545c53f6) :=
  labelled_rule ceb002137545c53f6 c318e866e782d32cc caaec4a267b523002 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @cdc2b1b079392c4a9) (by exact @c8aa9d66f68265eb7) (by decide) (by decide)

def c780a6c0c30737a8c : Rule (edge c7a2268ec41c323fc) :=
  labelled_rule c7a2268ec41c323fc ce184b2d5dc92059c c0f586ec1a78440ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3)]).get
    3 4 (by exact @c0b9f34a2f0e45f5f) (by exact @c07d24bc5f9bf24bb) (by decide) (by decide)

def ccc5a4ef69349154e : Rule (edge c7a2268ec41c323fc) :=
  labelled_rule c7a2268ec41c323fc cf6e31052a120d75e c61c0e340bc2fa168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4)]).get
    2 5 (by exact @c7a9b827b73cf5980) (by exact @c702a2437bd6fe094) (by decide) (by decide)

def ce5f8f6aabd2ad072 : Rule (edge c7a2268ec41c323fc) :=
  labelled_rule c7a2268ec41c323fc c4781a4657d72e7b6 caaec4a267b523002 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inr (.inl 4), .inr (.inl 5)]).get
    1 6 (by exact @cd06fbaed28e3fe49) (by exact @c8aa9d66f68265eb7) (by decide) (by decide)

def c30294e2018f76306 : Rule (edge ceb002137545c53f6) :=
  labelled_rule ceb002137545c53f6 ca62d18ca48b3dfa8 c61c0e340bc2fa168 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4)]).get
    4 5 (by exact @c0438b30a0b68fe7b) (by exact @c702a2437bd6fe094) (by decide) (by decide)

noncomputable def cefce5d5b88c081f8 : PortOrder.Rule (edge c16b3176303640b02) :=
  PortOrder.labelled c16b3176303640b02 (PortOrder.four 2 0 10 0) (PortOrder.four 2 0 11 0) (PortOrder.four 12 0 11 0)
    (PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c50535efe53320206 c506505ea77394bb5) (PortOrder.four_bounds c1fbf6d32ad0cb882 c506505ea77394bb5 c50535efe53320206 c506505ea77394bb5 (by exact @cb9ea8b28f7e03af2) (by exact @c7227043c9b76d235) (by exact @c189a949350befae5) (by exact @c7227043c9b76d235))
    c0e8a80d393d4d439 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c16b3176303640b02.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c1fbf6d32ad0cb882 c506505ea77394bb5 c50535efe53320206 c506505ea77394bb5) p)) (c0e8a80d393d4d439 e.1) (c0e8a80d393d4d439 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cdb035c0959c4f80f : PortOrder.Middle (edge c88d1e627b0761e2c) 28 13 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c88d1e627b0761e2c) c18ae735e395f6614 28 13 15 {0}
    [(12,0,true,0), (13,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0), (14,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c88d1e627b0761e2c) (edge c4781a4657d72e7b6) c18ae735e395f6614 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8ac7ccb33be1c5cc : Universal (edge cbb467defd37c8a8b) 15 :=
  combine_pieces cbb467defd37c8a8b c34528b204d6d708e c86654c5068552f0f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    8 10 (by exact @ccd00be39ba661236) (by exact @ce31f187b17f6f371) (by decide) (by decide)

theorem c621be6f8c9734f12 : PortOrder.Middle (edge c3dd3162e36d50b82) 30 14 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c3dd3162e36d50b82) c28ee27672f087794 30 14 16 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0), (15,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c3dd3162e36d50b82) (edge c4781a4657d72e7b6) c28ee27672f087794 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c500611a77dbd1f9a : Universal (edge cdec10b59f23c3b36) 16 :=
  combine_pieces cdec10b59f23c3b36 ce9a9fe1773e586bb c50535efe53320206 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @ce3ccd51c0f0b29af) (by exact @c189a949350befae5) (by decide) (by decide)

theorem c35a8d6bc0a50f780 : PortOrder.Middle (edge cc3ee1309bf13cbd7) 32 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc3ee1309bf13cbd7) c35af190439e57325 32 15 18 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (10,9,false,0), (11,9,false,0), (6,4,true,0), (16,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc3ee1309bf13cbd7) (edge c4781a4657d72e7b6) c35af190439e57325 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c08a769378c796971 : Universal (edge c555b072b496aef5f) 17 :=
  combine_pieces c555b072b496aef5f c21d6b4b6e2e72874 c50535efe53320206 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 11 (by exact @c96a43e456a0e89a4) (by exact @c189a949350befae5) (by decide) (by decide)

theorem c47224243b0a3b4c4 : PortOrder.Middle (edge ceedc148918a57de6) 34 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge ceedc148918a57de6) c2ac5dcf935317cd9 34 16 18 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0), (17,0,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ceedc148918a57de6) (edge c4781a4657d72e7b6) c2ac5dcf935317cd9 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8d09ba2b2dcc2367 : Universal (edge cce6ec8e7333a28c6) 18 :=
  combine_pieces cce6ec8e7333a28c6 c66fe8c4eedcf99b7 c50535efe53320206 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 11 (by exact @c05e2d8f6662d9e7a) (by exact @c189a949350befae5) (by decide) (by decide)

def c42f665ad639e5dda : Rule (edge ceedc148918a57de6) :=
  labelled_rule ceedc148918a57de6 c21d6b4b6e2e72874 c30bcd248b9ad30f2 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 19 (by exact @c96a43e456a0e89a4) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

theorem c74078a38219b19a4 : PortOrder.Middle (edge c7ba4c2aefef4e280) 36 17 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c7ba4c2aefef4e280) cab8b0231d563b825 36 17 18 {0}
    [(12,0,true,0), (13,0,true,0), (14,0,true,0), (15,0,true,0), (16,0,true,0), (17,0,true,0), (18,0,true,0), (1,12,true,0), (2,1,false,0), (7,1,false,0), (3,2,true,0), (8,7,false,0), (4,3,false,0), (9,8,false,0), (5,4,true,0), (6,4,true,0), (10,9,false,0), (11,9,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c7ba4c2aefef4e280) (edge c4781a4657d72e7b6) cab8b0231d563b825 {0} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c4b23de2a73d2b5ca : Universal (edge c19e7ba17e7ce8a8c) 19 :=
  combine_pieces c19e7ba17e7ce8a8c c7fad7dbefe3c57fe c50535efe53320206 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 11 (by exact @c4e779bf0a02d3a83) (by exact @c189a949350befae5) (by decide) (by decide)

def c3a443c57c9e7ae2d : Rule (edge c7ba4c2aefef4e280) :=
  labelled_rule c7ba4c2aefef4e280 c66fe8c4eedcf99b7 c30bcd248b9ad30f2 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @c05e2d8f6662d9e7a) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

def c4e17c390957afa71 : Rule (edge c7b23c75bcb3c8585) :=
  labelled_rule c7b23c75bcb3c8585 c7fad7dbefe3c57fe c30bcd248b9ad30f2 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @c4e779bf0a02d3a83) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

theorem c49e15d18c0b024e2 : PortOrder.Middle (edge c5bbd1174d2870caa) 29 12 15 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5bbd1174d2870caa) c8d4aa22e0a24a807 29 12 15 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5bbd1174d2870caa) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 15 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5554888382e7ffa8 : Universal (edge cd9f6f59090b8c7ef) 16 :=
  combine_pieces cd9f6f59090b8c7ef c34528b204d6d708e cfbbb6da0e3949314 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 11 (by exact @ccd00be39ba661236) (by exact @ca9f126e8a8c7de1b) (by decide) (by decide)

theorem cf583bd5a5c138628 : PortOrder.Middle (edge cf59e687cb77d32e0) 31 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge cf59e687cb77d32e0) c867746e526138f54 31 13 16 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cf59e687cb77d32e0) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c0a2d6465244f5eb2 : PortOrder.Middle (edge c696b3a645cf8d9bc) 33 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c696b3a645cf8d9bc) c4ebe8a20e51268a3 33 14 17 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c696b3a645cf8d9bc) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c19a47f71a24c1ca7 : Universal (edge c89ca70d91f36816c) 18 :=
  combine_pieces c89ca70d91f36816c c34c48e5c53b21761 c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 11 (by exact @c4ce36e91b7f556f8) (by exact @c189a949350befae5) (by decide) (by decide)

def c482e9cb89ec3fb5a : Rule (edge c817d812d7dc9c0d1) :=
  labelled_rule c817d812d7dc9c0d1 c23c160a343dda29e cae1a3bbdcfafa9cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c862e26e5eb956ad3) (by decide) (by decide)

def c50f5c4ed17bb6d9e : Rule (edge c91302c306f2abd8e) :=
  labelled_rule c91302c306f2abd8e c23c160a343dda29e c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 4 (by exact @c3eac7d81e22cfc6b) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c955d025ccda11e35 : Rule (edge c91302c306f2abd8e) :=
  labelled_rule c91302c306f2abd8e c7517c4eb6b9365ab ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 3 (by exact @c33502228f278a7e3) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def ced7a38a78243ccff : Rule (edge c46875971478dfab4) :=
  labelled_rule c46875971478dfab4 ce184b2d5dc92059c c754bb933599995cc ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c0b9f34a2f0e45f5f) (by exact @c6c42a963d26568b1) (by decide) (by decide)

theorem c4f50a3c281850f89 : PortOrder.Middle (edge cd2c9e08066379f40) 35 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cd2c9e08066379f40) c6f4c42ad2995fc58 35 16 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,true,0), (3,2,true,0), (8,7,true,0), (4,3,false,0), (5,3,false,0), (9,8,true,0), (10,8,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cd2c9e08066379f40) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c8951dff0d3182907 : Universal (edge cf4418266d429d7de) 19 :=
  combine_pieces cf4418266d429d7de c96c41e37559dd2b6 c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 11 (by exact @cbc9e560ed3051062) (by exact @c189a949350befae5) (by decide) (by decide)

def c08e37cca8142aa98 : Rule (edge cb2c7f8e61b663342) :=
  labelled_rule cb2c7f8e61b663342 c610b7f39ce6e06a1 cae1a3bbdcfafa9cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 9 (by exact @c3ce7e2d578d5b7e1) (by exact @c862e26e5eb956ad3) (by decide) (by decide)

def c544c8fca61ae4570 : Rule (edge c48ccc793befd152b) :=
  labelled_rule c48ccc793befd152b c610b7f39ce6e06a1 c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 4 (by exact @c3ce7e2d578d5b7e1) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem cc827a5a30d607dbb : Universal (edge cc13cd1b62416b086) 13 :=
  combine_pieces cc13cd1b62416b086 c96c41e37559dd2b6 cf6e31052a120d75e ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 2 (by exact @cbc9e560ed3051062) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c2e479e31a636baac : Rule (edge c48ccc793befd152b) :=
  labelled_rule c48ccc793befd152b c69d8d0d152c89ee5 ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 3 (by exact @cc9f72d394a53c4be) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c839bc17dd74819cf : Rule (edge cb2c7f8e61b663342) :=
  labelled_rule cb2c7f8e61b663342 c3f6352820471d48b c31a315bceec507b8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 14 (by exact @cd861718e78dd3fa6) (by exact @cae352701552748f8) (by decide) (by decide)

def c8c2cb25495b8ba28 : Rule (edge cda78a8d771f9d45b) :=
  labelled_rule cda78a8d771f9d45b c69d8d0d152c89ee5 c30bcd248b9ad30f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @cc9f72d394a53c4be) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

theorem c75e6937c60bf2512 : PortOrder.Middle (edge cc9bcb6019eb5174b) 37 17 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge cc9bcb6019eb5174b) cdf0a28acf3bf3a76 37 17 18 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cc9bcb6019eb5174b) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c8dcb723e66aa0c0b : Rule (edge c808a6665fed3ac0d) :=
  labelled_rule c808a6665fed3ac0d c8fc51f7eb37c7936 cae1a3bbdcfafa9cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 9 (by exact @c9a42a21c55c730d0) (by exact @c862e26e5eb956ad3) (by decide) (by decide)

def c349dd7ce3eaf153f : Rule (edge c67c7c4c61cbd6976) :=
  labelled_rule c67c7c4c61cbd6976 c8fc51f7eb37c7936 c147beb9bb9d8fad7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 4 (by exact @c9a42a21c55c730d0) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def ce4643e332c15cc5b : Rule (edge c67c7c4c61cbd6976) :=
  labelled_rule c67c7c4c61cbd6976 c014a5221047c15a2 ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 3 (by exact @cc8b27ec988f3f5f0) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def cb62fe02dc16647e8 : Rule (edge cc9bcb6019eb5174b) :=
  labelled_rule cc9bcb6019eb5174b c014a5221047c15a2 c30bcd248b9ad30f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @cc8b27ec988f3f5f0) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

theorem c4d9b6ce968e8605d : PortOrder.Middle (edge c0e6cf8882cb8e88e) 31 14 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c0e6cf8882cb8e88e) cdbccbc9a29336aa9 31 14 17 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c0e6cf8882cb8e88e) (edge c4781a4657d72e7b6) cdbccbc9a29336aa9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c3884e070508c2d79 : Universal (edge ca595167e99172dd3) 17 :=
  combine_pieces ca595167e99172dd3 c34528b204d6d708e c0f2fc5f9b9475ce0 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 12 (by exact @ccd00be39ba661236) (by exact @c348a44b3e8acd11f) (by decide) (by decide)

theorem c87eedbaad09b48a6 : PortOrder.Middle (edge c2c0ce567d51175a5) 33 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c2c0ce567d51175a5) c5fa71c215114e8e9 33 15 18 {3}
    [(2,3,true,0), (4,3,true,0), (1,2,false,0), (0,1,true,0), (6,0,false,0), (11,0,false,0), (7,6,false,0), (12,11,false,0), (8,7,false,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (9,8,false,0), (10,8,false,0), (5,3,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c2c0ce567d51175a5) (edge c4781a4657d72e7b6) c5fa71c215114e8e9 {3} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c1a16132df17e9d49 : Universal (edge ca223d1850473172f) 18 :=
  combine_pieces ca223d1850473172f c16c79a23bb67a484 c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 11 (by exact @c8fd761d728921ebc) (by exact @c189a949350befae5) (by decide) (by decide)

def cf69a656be91ce95a : Rule (edge c7a6ae69638d2fc56) :=
  labelled_rule c7a6ae69638d2fc56 c4038fb9b25c265fd c676a08db7526f78d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3]).get
    4 5 (by exact @cc08c759421f57f75) (by exact @c25a020e1a41ffef7) (by decide) (by decide)

def c3741ffbd73312b2a : Rule (edge c7a6ae69638d2fc56) :=
  labelled_rule c7a6ae69638d2fc56 ca282e1e1c9e3dbd2 ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 3 (by exact @cc5ecbedd8b054a9b) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

def c19f4122709c59277 : Rule (edge c5c8f95997cc36621) :=
  labelled_rule c5c8f95997cc36621 ca282e1e1c9e3dbd2 c10aa6f708cf58151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 5 (by exact @cc5ecbedd8b054a9b) (by exact @c97c2f55ba95d6848) (by decide) (by decide)

def c168f52349faafab9 : Rule (edge c5c8f95997cc36621) :=
  labelled_rule c5c8f95997cc36621 ce184b2d5dc92059c c310b72a808fa5a12 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 11 (by exact @c0b9f34a2f0e45f5f) (by exact @c80bea6bbc2f52a85) (by decide) (by decide)

theorem c51d5cd502a488161 : PortOrder.Middle (edge c75898b0bdc017ed6) 35 16 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c75898b0bdc017ed6) c6f4c42ad2995fc58 35 16 18 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (17,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (18,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c75898b0bdc017ed6) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cf05c65473d5b2ca8 : Universal (edge c0857a6e019e86e30) 19 :=
  combine_pieces c0857a6e019e86e30 c1e9a23e9944f1979 c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 11 (by exact @cc1895bc35dc55235) (by exact @c189a949350befae5) (by decide) (by decide)

def c4d112d5349a8b176 : Rule (edge c0a5632c1312041fb) :=
  labelled_rule c0a5632c1312041fb c23c160a343dda29e c676a08db7526f78d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inl 3, .inl 4]).get
    5 5 (by exact @c3eac7d81e22cfc6b) (by exact @c25a020e1a41ffef7) (by decide) (by decide)

def cbe395dad52bc7ee3 : Rule (edge c0a5632c1312041fb) :=
  labelled_rule c0a5632c1312041fb c7ee418bb889beef0 ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 3 (by exact @cb03968306f208b9c) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem c148bdbf3f071fb57 : Universal (edge c7d359e1e5f8adb6e) 13 :=
  combine_pieces c7d359e1e5f8adb6e c1e9a23e9944f1979 cc7fecc34dec86e67 ([.inr 0, .inr 1, .inr 2, .inr 3, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 4 (by exact @cc1895bc35dc55235) (by exact @c57cd45e897afaf52) (by decide) (by decide)

def c22976726ada2e508 : Rule (edge cc9815b31d8ea0411) :=
  labelled_rule cc9815b31d8ea0411 c7ee418bb889beef0 c10aa6f708cf58151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 5 (by exact @cb03968306f208b9c) (by exact @c97c2f55ba95d6848) (by decide) (by decide)

def cdec464aa859b584c : Rule (edge c75898b0bdc017ed6) :=
  labelled_rule c75898b0bdc017ed6 c7ee418bb889beef0 c30bcd248b9ad30f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @cb03968306f208b9c) (by exact @cc2710f04d32b7a2c) (by decide) (by decide)

theorem c0d62947111fd4adf : PortOrder.Middle (edge c284ed4125a0410f0) 33 15 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c284ed4125a0410f0) c4ebe8a20e51268a3 33 15 18 {12}
    [(11,12,true,0), (16,12,true,0), (17,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,false,0), (3,2,false,0), (8,7,false,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (10,8,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c284ed4125a0410f0) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c34712ced28ac6564 : Rule (edge cbbc1216a540f49fd) :=
  labelled_rule cbbc1216a540f49fd c6c3316ce2b838189 c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 7 (by exact @c86bb281a07ad575a) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def cbe414a2c5710b274 : Rule (edge c149d5fdc1702e371) :=
  labelled_rule c149d5fdc1702e371 c20fc357fe67f490b c0eaa6a09a6905406 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 7 (by exact @c0e834b2cc3183713) (by exact @cb7138dbaca0f1443) (by decide) (by decide)

def cbcf40fb29eb9df8f : Rule (edge caaefdb9ed5563c3a) :=
  labelled_rule caaefdb9ed5563c3a c20fc357fe67f490b c10aa6f708cf58151 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 5 (by exact @c0e834b2cc3183713) (by exact @c97c2f55ba95d6848) (by decide) (by decide)

def c4063fc49f0249744 : Rule (edge c48dce467bc428bae) :=
  labelled_rule c48dce467bc428bae c333a878e83ea8d96 c8807c1ece78be7da ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5)]).get
    3 6 (by exact @c23283b870e88006f) (by exact @cbcad2ae792ea63b9) (by decide) (by decide)

def cc0486d7aa65af8c8 : Rule (edge cce9fc33ae08b6d89) :=
  labelled_rule cce9fc33ae08b6d89 c318e866e782d32cc c8807c1ece78be7da ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5)]).get
    2 6 (by exact @cdc2b1b079392c4a9) (by exact @cbcad2ae792ea63b9) (by decide) (by decide)

def c90d2f216a971c789 : Rule (edge cfb0604fbb5a9f63f) :=
  labelled_rule cfb0604fbb5a9f63f cc0d28fdd0f709c6b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 0 (by exact @cba6e55a7c99b0571) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ccf46dfb5ed79d478 : Rule (edge cfb0604fbb5a9f63f) :=
  labelled_rule cfb0604fbb5a9f63f c20fc357fe67f490b ce184b2d5dc92059c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    5 3 (by exact @c0e834b2cc3183713) (by exact @c0b9f34a2f0e45f5f) (by decide) (by decide)

theorem s43cap (r t : ℕ) : s43cost r t≤0 := by
  have core : s43coreCost t≤0 := by unfold s43coreCost; omega
  by_cases enough : 5≤r+2*t+0
  · have fallback : max (s43coreCost t) (5-(r+2*t))≤0 := by omega
    have pick (q : Prop) [Decidable q] (a b : ℕ) (ha : a≤0) (hb : b≤0) :
        (if q then a else b)≤0 := by split <;> assumption
    unfold s43cost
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

theorem ccb7cf56496c3cafe : Universal (edge cf12c4754a7b954f2) 11 :=
  combine_pieces cf12c4754a7b954f2 c92db8536e87fcf72 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6]).get
    10 4 (by exact @c67af0a0337f66fbc) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c9030f070895ce147 : Universal (edge c31f6c43463d4301a) 24 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c31f6c43463d4301a) 24 _ R ht size
  intro U _ R ht size
  exact c1db826ac558acfef.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

theorem cd0e510d5953edca5 : Universal (edge c42a968e0b27f30f5) 26 := by
  intro V _ R ht size
  apply Rooting.by_reversal (D:=edge c42a968e0b27f30f5) 26 _ R ht size
  intro U _ R ht size
  exact ca86f3ec9f5b7be17.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)

noncomputable def c7b2d554aa280490f : PortOrder.Rule (edge c52792b57f35a8a10) :=
  PortOrder.labelled c52792b57f35a8a10 (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 13 11 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 cbae3feb513102b2d c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 cbae3feb513102b2d c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @ca0d623bc6f942077) (by exact @c7227043c9b76d235))
    c3006896dd39c50ee (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c52792b57f35a8a10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 cbae3feb513102b2d c506505ea77394bb5) p)) (c3006896dd39c50ee e.1) (c3006896dd39c50ee e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca5ecd6471b12721d : Universal (edge c13819a047b221c28) 12 :=
  combine_pieces c13819a047b221c28 ce9a9fe1773e586bb c2ccf8d9a4f042fd1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 7 (by exact @ce3ccd51c0f0b29af) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem cfddf5f682f020ba1 : Universal (edge c86c3bfcde81ea5ff) 13 :=
  combine_pieces c86c3bfcde81ea5ff c21d6b4b6e2e72874 c2ccf8d9a4f042fd1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 7 (by exact @c96a43e456a0e89a4) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem c467d53fc082273ea : Universal (edge cc7f07ccc878a7ebe) 14 :=
  combine_pieces cc7f07ccc878a7ebe c66fe8c4eedcf99b7 c2ccf8d9a4f042fd1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 7 (by exact @c05e2d8f6662d9e7a) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem c101b4cbd28b80562 : Universal (edge cf3145ac20698ecf3) 15 :=
  combine_pieces cf3145ac20698ecf3 c7fad7dbefe3c57fe c2ccf8d9a4f042fd1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 7 (by exact @c4e779bf0a02d3a83) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem c3dba2d2faa9c986f : Universal (edge cdc667e37743f009c) 16 :=
  combine_pieces cdc667e37743f009c c2173d6f991883e70 c2ccf8d9a4f042fd1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 7 (by exact @c7296313d02fa6288) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem ca29329e6f78ec9de : Universal (edge c9a3e18b897c57fc3) 10 :=
  combine_pieces c9a3e18b897c57fc3 c99e2fdd448761175 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3]).get
    8 4 (by exact @ca167a33c1f4df910) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c74273aea5ebb4dec : PortOrder.Middle (edge c87d6ca3a34009799) 29 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c87d6ca3a34009799) c8d4aa22e0a24a807 29 13 16 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (9,8,false,0), (5,3,true,0), (14,12,true,0), (15,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c87d6ca3a34009799) (edge c4781a4657d72e7b6) c8d4aa22e0a24a807 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 14 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cac0b54d3f20160f2 : Universal (edge c95a32a9694627dfb) 12 :=
  combine_pieces c95a32a9694627dfb c2ccf8d9a4f042fd1 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    7 7 (by exact @c5a4e2cacbd740d04) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c38cb314cee2fb279 : PortOrder.Middle (edge c64e7fb63554532e6) 31 13 17 := by
  intro R ht deg
  apply ScoreSeed.run (edge c64e7fb63554532e6) c867746e526138f54 31 13 17 {12}
    [(11,12,false,0), (13,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (14,12,true,0), (15,12,true,0), (16,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c64e7fb63554532e6) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 17 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c5dae3387ad8c0244 : Universal (edge c16b7c4dac961a95b) 13 :=
  combine_pieces c16b7c4dac961a95b c27f045482b4c24b2 c2ccf8d9a4f042fd1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 7 (by exact @c76806c73759d4979) (by exact @c5a4e2cacbd740d04) (by decide) (by decide)

theorem cbf0e37adfb4fcdb2 : Universal (edge c033f7108dab239b7) 13 :=
  combine_pieces c033f7108dab239b7 c9b864fd615b544d6 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 6 (by exact @cf85807a9c359c955) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c6b986e2a8bd509c7 : Rule (edge cde7ac3fa551b0aba) :=
  labelled_rule cde7ac3fa551b0aba c4038fb9b25c265fd c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

def c094d5fe7723316be : Rule (edge cde7ac3fa551b0aba) :=
  labelled_rule cde7ac3fa551b0aba c7f26bb9220e70106 c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 8 (by exact @ccc703347109a2ab0) (by exact @ca167a33c1f4df910) (by decide) (by decide)

theorem ca1d97766ae369d5e : PortOrder.Middle (edge c5670a799b1b1f9bb) 33 13 18 := by
  intro R ht deg
  apply ScoreSeed.run (edge c5670a799b1b1f9bb) c4ebe8a20e51268a3 33 13 18 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (15,12,true,0), (16,12,true,0), (17,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c5670a799b1b1f9bb) (edge c4781a4657d72e7b6) c4ebe8a20e51268a3 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 16 18 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem c66bffd91e910c67e : Universal (edge c0ff8ffbe6dd9b5b7) 19 :=
  combine_pieces c0ff8ffbe6dd9b5b7 c34c48e5c53b21761 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @c4ce36e91b7f556f8) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem c0310d4341233cfa2 : Universal (edge c147edd36d910d09d) 14 :=
  combine_pieces c147edd36d910d09d c754bb933599995cc ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 6 (by exact @c6c42a963d26568b1) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c576e39d2a3517c38 : Rule (edge c19ec61e856fa8bab) :=
  labelled_rule c19ec61e856fa8bab c23c160a343dda29e c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem ca58857233a2811b2 : PortOrder.Middle (edge cefb69f259a6c2ca5) 35 15 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cefb69f259a6c2ca5) c6f4c42ad2995fc58 35 15 19 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (5,3,true,0), (9,8,false,0), (16,12,true,0), (17,12,true,0), (18,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cefb69f259a6c2ca5) (edge c4781a4657d72e7b6) c6f4c42ad2995fc58 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 17 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cbadef663d57155d6 : Universal (edge c09b97b6593abec71) 20 :=
  combine_pieces c09b97b6593abec71 c96c41e37559dd2b6 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @cbc9e560ed3051062) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem c5ff3b5ac48af2fea : Universal (edge c4b6c4d990c2d1799) 15 :=
  combine_pieces c4b6c4d990c2d1799 c31a315bceec507b8 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 6 (by exact @cae352701552748f8) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c08f3f762dba61d4c : Rule (edge ceac1c9e58f0c4147) :=
  labelled_rule ceac1c9e58f0c4147 c610b7f39ce6e06a1 c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem c54930caf14c6f2ba : PortOrder.Middle (edge ca0f36c6f4d25b048) 37 17 20 := by
  intro R ht deg
  apply ScoreSeed.run (edge ca0f36c6f4d25b048) cdf0a28acf3bf3a76 37 17 20 {12}
    [(11,12,false,0), (13,12,true,0), (14,12,true,0), (15,12,true,0), (16,12,true,0), (17,12,true,0), (0,11,false,0), (1,0,true,0), (6,0,true,0), (2,1,false,0), (7,6,false,0), (3,2,false,0), (8,7,true,0), (10,7,true,0), (4,3,true,0), (9,8,false,0), (5,3,true,0), (18,12,true,0), (19,12,true,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge ca0f36c6f4d25b048) (edge c4781a4657d72e7b6) cdf0a28acf3bf3a76 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 18 20 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def c46493c11ececc203 : Rule (edge cbab7a63602038363) :=
  labelled_rule cbab7a63602038363 c8fc51f7eb37c7936 c92db8536e87fcf72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 10 (by exact @c9a42a21c55c730d0) (by exact @c67af0a0337f66fbc) (by decide) (by decide)

theorem c2e3acfa826b57742 : PortOrder.Middle (edge cef8109d42738e4fa) 39 17 19 := by
  intro R ht deg
  apply ScoreSeed.run (edge cef8109d42738e4fa) cc675074238b14520 39 17 19 {12}
    [(11,12,true,0), (13,12,false,0), (14,12,false,0), (15,12,false,0), (16,12,false,0), (17,12,false,0), (18,12,false,0), (19,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (9,8,true,0), (4,3,false,0), (5,3,false,0), (20,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge cef8109d42738e4fa) (edge c4781a4657d72e7b6) cc675074238b14520 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 19 19 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

def cc0a72e31b6b8e55a : Rule (edge c0180fcdb6ed7c552) :=
  labelled_rule c0180fcdb6ed7c552 c0ac2352b3caf5ecb cd43ab3c35dd7935e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 12 (by exact @ca55cf2462b51fe6b) (by exact @c3e37c52051011f38) (by decide) (by decide)

theorem c05aed8c789dcfbf5 : PortOrder.Middle (edge c247b355a39334604) 31 13 16 := by
  intro R ht deg
  apply ScoreSeed.run (edge c247b355a39334604) c867746e526138f54 31 13 16 {12}
    [(11,12,true,0), (16,12,true,0), (13,12,false,0), (0,11,true,0), (1,0,false,0), (6,0,false,0), (2,1,true,0), (7,6,true,0), (3,2,true,0), (8,7,false,0), (10,7,false,0), (4,3,false,0), (9,8,true,0), (5,3,false,0), (14,12,false,0), (15,12,false,0)] (by decide) R ht deg
  exact ScoreSeed.start (edge c247b355a39334604) (edge c4781a4657d72e7b6) c867746e526138f54 {12} ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get
    1 15 16 (by exact @cd06fbaed28e3fe49) (by decide) (by decide) (by decide)
    R ht (fun v => (deg v).2) (by decide) (by decide)

theorem cb43e51dcf9c85564 : Universal (edge cdb9cc232a856da6e) 13 :=
  combine_pieces cdb9cc232a856da6e c42e61edf586c36ee ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    9 6 (by exact @c11ab24de65d1e436) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c920db67d2b5389e4 : Rule (edge cc70ac2acc2ec1144) :=
  labelled_rule cc70ac2acc2ec1144 c333a878e83ea8d96 c783d8d42ca6d47e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ce37964240f60e4cc) (by decide) (by decide)

def c27c7213c6dbd1158 : Rule (edge cc70ac2acc2ec1144) :=
  labelled_rule cc70ac2acc2ec1144 cab09b8411fb99fe2 c99e2fdd448761175 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 8 (by exact @c30a81c0e10b8ef08) (by exact @ca167a33c1f4df910) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

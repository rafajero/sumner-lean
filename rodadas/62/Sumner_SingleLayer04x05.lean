import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

noncomputable def cc75e6e0d77e4ed0d : PortOrder.Rule (edge cc7582c96596174ec) :=
  PortOrder.labelled cc7582c96596174ec (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc7582c96596174ec.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1095785d451a6eb5 : PortOrder.Rule (edge c1624ac53aa11bef6) :=
  PortOrder.labelled c1624ac53aa11bef6 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1624ac53aa11bef6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce637d8799fce6178 : PortOrder.Rule (edge cac7d4c5a1ce6e01a) :=
  PortOrder.labelled cac7d4c5a1ce6e01a (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac7d4c5a1ce6e01a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5b4a2274ddd5c6f0 : PortOrder.Rule (edge cdbb2da1f7fac41d0) :=
  PortOrder.labelled cdbb2da1f7fac41d0 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdbb2da1f7fac41d0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c2a067e12a4f4ced5 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5f30cd0da2401340 : PortOrder.Rule (edge c2952417a2e2b9cc3) :=
  PortOrder.labelled c2952417a2e2b9cc3 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2952417a2e2b9cc3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cbd3eb900bb8eff41 : Rule (edge c68812359351b2baa) :=
  labelled_rule c68812359351b2baa c506505ea77394bb5 c8a486646a9f179b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c6977c4d22b7d3ad5) (by decide) (by decide)

def cea205d783831f785 : Rule (edge ce43eb8ab345a389c) :=
  labelled_rule ce43eb8ab345a389c c57eb3b232a4fd9da c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c6d1123c8b96cddd8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7ef127e3ff904f3c : Universal (edge c64758f43a213f068) 16 :=
  combine_pieces c64758f43a213f068 c67b5206dbb3d89c8 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    16 2 (by exact @cecc96baecb207d85) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c0bbe84334bbfb097 : Universal (edge c0cc94124ad19bc44) 19 :=
  combine_pieces c0cc94124ad19bc44 c781525f525e11f87 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c487c93e484ba17fc) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cef60d2eed37a467a : Rule (edge c4412e8b2591babeb) :=
  labelled_rule c4412e8b2591babeb c6908af8c87dfe9b6 ce25cbce3c0f1f0b8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 18 (by exact @cad6b16d14ebaaee9) (by exact @c09ee4d533082214e) (by decide) (by decide)

noncomputable def cbde4b71f99ca0909 : PortOrder.Rule (edge cceec4d0c50bac40b) :=
  PortOrder.labelled cceec4d0c50bac40b (PortOrder.four 0 2 17 0) (PortOrder.four 0 2 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c52fee4e726a590b2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c52fee4e726a590b2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cacffcf1c4c19adf4) (by exact @c7227043c9b76d235))
    cd65473bb055b3354 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cceec4d0c50bac40b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c52fee4e726a590b2 c506505ea77394bb5) p)) (cd65473bb055b3354 e.1) (cd65473bb055b3354 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c304a1333db7efd8c : PortOrder.Rule (edge c490d658f358fd04d) :=
  PortOrder.labelled c490d658f358fd04d (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd43aedaa935ddbf3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cd43aedaa935ddbf3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c8104ea7589a3aa44) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c490d658f358fd04d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd43aedaa935ddbf3 c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6cb145b1a4462157 : PortOrder.Rule (edge c490d658f358fd04d) :=
  PortOrder.labelled c490d658f358fd04d (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c490d658f358fd04d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb8341a0de9fb7010 : PortOrder.Rule (edge c490d658f358fd04d) :=
  PortOrder.labelled c490d658f358fd04d (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c490d658f358fd04d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb1bcd4b83f9e640e : PortOrder.Rule (edge c4f5b270ac6705261) :=
  PortOrder.labelled c4f5b270ac6705261 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c50e1887d79b242ae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c50e1887d79b242ae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c6d24439eb373d7c4) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f5b270ac6705261.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c50e1887d79b242ae c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c644607dbd348bf92 : PortOrder.Rule (edge c4f5b270ac6705261) :=
  PortOrder.labelled c4f5b270ac6705261 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f5b270ac6705261.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c44362ccf7d49b192 : PortOrder.Rule (edge c4f5b270ac6705261) :=
  PortOrder.labelled c4f5b270ac6705261 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4f5b270ac6705261.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7a535752739fec8f : PortOrder.Rule (edge ce0a4aee7a71ddaff) :=
  PortOrder.labelled ce0a4aee7a71ddaff (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cab21c5b1e6ead5c3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cab21c5b1e6ead5c3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c26cf0978a540612f) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce0a4aee7a71ddaff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cab21c5b1e6ead5c3 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7718645bb4a003ac : PortOrder.Rule (edge ce0a4aee7a71ddaff) :=
  PortOrder.labelled ce0a4aee7a71ddaff (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce0a4aee7a71ddaff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77ff9e25bf8fa61e : PortOrder.Rule (edge ce0a4aee7a71ddaff) :=
  PortOrder.labelled ce0a4aee7a71ddaff (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce0a4aee7a71ddaff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13c66854e6f67635 : PortOrder.Rule (edge cc0088e7292f8041c) :=
  PortOrder.labelled cc0088e7292f8041c (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb492f1e3c63e157a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cb492f1e3c63e157a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5167c28d316e5671) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc0088e7292f8041c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb492f1e3c63e157a c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2d5cea96fecd2f33 : PortOrder.Rule (edge cc0088e7292f8041c) :=
  PortOrder.labelled cc0088e7292f8041c (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc0088e7292f8041c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c98279a197c313e47 : PortOrder.Rule (edge cc0088e7292f8041c) :=
  PortOrder.labelled cc0088e7292f8041c (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc0088e7292f8041c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4298a68f0f4743a5 : PortOrder.Rule (edge c05e19a91bd62e826) :=
  PortOrder.labelled c05e19a91bd62e826 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 19 1 13 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c05e19a91bd62e826.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbaf9d12081db8f24 : PortOrder.Rule (edge c05e19a91bd62e826) :=
  PortOrder.labelled c05e19a91bd62e826 (PortOrder.four 7 1 11 0) (PortOrder.four 7 1 12 0) (PortOrder.four 18 19 12 0)
    (PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c9a42a21c55c730d0) (by exact @cd06fbaed28e3fe49) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c417be6c008207f6a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c05e19a91bd62e826.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c8fc51f7eb37c7936 c4781a4657d72e7b6 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c417be6c008207f6a e.1) (c417be6c008207f6a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca37c89f08e0652d8 : PortOrder.Rule (edge caffb28dfafb116e6) :=
  PortOrder.labelled caffb28dfafb116e6 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c2e2d539948ce14b5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c2e2d539948ce14b5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c797e494a08674aa4) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caffb28dfafb116e6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c2e2d539948ce14b5 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c286369e04b8a199f : PortOrder.Rule (edge caffb28dfafb116e6) :=
  PortOrder.labelled caffb28dfafb116e6 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caffb28dfafb116e6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8d7aa47a4bc1038c : PortOrder.Rule (edge caffb28dfafb116e6) :=
  PortOrder.labelled caffb28dfafb116e6 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caffb28dfafb116e6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5099293bfe91f6f9 : PortOrder.Rule (edge c2e9a3fd31aa0d11e) :=
  PortOrder.labelled c2e9a3fd31aa0d11e (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb8ea5089230c7892 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cb8ea5089230c7892 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c0e3b7d460cb9c94d) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e9a3fd31aa0d11e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb8ea5089230c7892 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c44bdb375cae732ff : PortOrder.Rule (edge c2e9a3fd31aa0d11e) :=
  PortOrder.labelled c2e9a3fd31aa0d11e (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e9a3fd31aa0d11e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3a10bd6f12487e91 : PortOrder.Rule (edge c2e9a3fd31aa0d11e) :=
  PortOrder.labelled c2e9a3fd31aa0d11e (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2e9a3fd31aa0d11e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f2cea9b87b0d241 : PortOrder.Rule (edge c02be46c3d0dfbf95) :=
  PortOrder.labelled c02be46c3d0dfbf95 (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce6ce17dd5b2441f4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce6ce17dd5b2441f4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c65d7127b3642e3d7) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02be46c3d0dfbf95.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce6ce17dd5b2441f4 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c811f3a9c15b71688 : PortOrder.Rule (edge c02be46c3d0dfbf95) :=
  PortOrder.labelled c02be46c3d0dfbf95 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 5 18 17 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02be46c3d0dfbf95.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd1997c34ddb2bed5 : PortOrder.Rule (edge c02be46c3d0dfbf95) :=
  PortOrder.labelled c02be46c3d0dfbf95 (PortOrder.four 5 2 11 0) (PortOrder.four 5 2 12 0) (PortOrder.four 18 2 14 0)
    (PortOrder.forests c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cdc2b1b079392c4a9) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c660a5fac261216af (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02be46c3d0dfbf95.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c318e866e782d32cc c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c660a5fac261216af e.1) (c660a5fac261216af e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbb25416e689458c8 : PortOrder.Rule (edge ca26b091f6970c0e4) :=
  PortOrder.labelled ca26b091f6970c0e4 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd4981e77df3fc430 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cd4981e77df3fc430 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5b846ffa96db23cb) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca26b091f6970c0e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd4981e77df3fc430 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3195fc5c52f38886 : PortOrder.Rule (edge ca26b091f6970c0e4) :=
  PortOrder.labelled ca26b091f6970c0e4 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca26b091f6970c0e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccc87c66fc0187292 : PortOrder.Rule (edge ca26b091f6970c0e4) :=
  PortOrder.labelled ca26b091f6970c0e4 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c602795b04db51cdc) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca26b091f6970c0e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 c2a067e12a4f4ced5 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cec2aee06dbfaff1d : Rule (edge cceaead147171f756) :=
  labelled_rule cceaead147171f756 c9a9ffac3466fd3f2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c216a4f044abcbd15 : Universal (edge c4aa5810eb71f38d4) 11 :=
  LeafCertificates.relabel c4aa5810eb71f38d4 c88dd149036209be0 ([1, 0, 5, 6, 7, 2, 3, 4]).get false (by decide) (by decide) (by exact @c2877cc28b07ebea3) (by decide)

def cad161094decf02aa : Rule (edge cb330399d4671849e) :=
  labelled_rule cb330399d4671849e c562addf86560c517 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c71b750d2d1e02dc1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4a00b9e73c7350ff : Rule (edge c6d2a12b5a8ed3ef6) :=
  labelled_rule c6d2a12b5a8ed3ef6 c24b2096a9bbb7b2e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c58c8d770e4086f96) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c6d87620fc445e990 : PortOrder.Rule (edge c1466a33944481ca8) :=
  PortOrder.labelled c1466a33944481ca8 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1466a33944481ca8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8597e0129c3d9d01 : PortOrder.Rule (edge c29a573e1dff8b442) :=
  PortOrder.labelled c29a573e1dff8b442 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c29a573e1dff8b442.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce1a6001ccd091440 : PortOrder.Rule (edge c2f00f92f120fb750) :=
  PortOrder.labelled c2f00f92f120fb750 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2f00f92f120fb750.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c012efc3c70a993a9 : PortOrder.Rule (edge c00dff2ff94d40e3e) :=
  PortOrder.labelled c00dff2ff94d40e3e (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c00dff2ff94d40e3e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd06d55276773be9d : PortOrder.Rule (edge c3a700d5ad4832e0a) :=
  PortOrder.labelled c3a700d5ad4832e0a (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3a700d5ad4832e0a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd2f2d2e57aa4dbd9 : PortOrder.Rule (edge c1f84b4df35db4e36) :=
  PortOrder.labelled c1f84b4df35db4e36 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1f84b4df35db4e36.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce8548620b5e449c3 : PortOrder.Rule (edge ccafc0d48bf4afa3f) :=
  PortOrder.labelled ccafc0d48bf4afa3f (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccafc0d48bf4afa3f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cea5e61cb1be869d9 : Rule (edge cf0b68d36a94e39b8) :=
  labelled_rule cf0b68d36a94e39b8 c9b171a8941068053 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c7a2452107412eeb1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ced93a7689c2c0c2f : Universal (edge ce0e890f3635f5a20) 19 :=
  by_window ([c59f349766008cf00, c7a4d84bc5ed1b726] : List (Rule (edge ce0e890f3635f5a20))).get 19 7 0 (by decide) (by decide)

noncomputable def cc1544e7649a07a9d : PortOrder.Rule (edge ce42285c84011bae2) :=
  PortOrder.labelled ce42285c84011bae2 (PortOrder.four 0 3 12 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca9694499bbe3f2cf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ca9694499bbe3f2cf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c4af650b95a53ef3f) (by exact @c7227043c9b76d235))
    c82a3409d6c48927a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce42285c84011bae2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ca9694499bbe3f2cf c506505ea77394bb5) p)) (c82a3409d6c48927a e.1) (c82a3409d6c48927a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1af18f9d42d97deb : PortOrder.Rule (edge ce42285c84011bae2) :=
  PortOrder.labelled ce42285c84011bae2 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 15 1 13 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce42285c84011bae2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c56abf5d905f8293c : PortOrder.Rule (edge ce42285c84011bae2) :=
  PortOrder.labelled ce42285c84011bae2 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 12 0) (PortOrder.four 14 15 12 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c4f349b7484405660 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce42285c84011bae2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c4f349b7484405660 e.1) (c4f349b7484405660 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceb8436e38ac39ddf : PortOrder.Rule (edge c7e3ea16a05a9f325) :=
  PortOrder.labelled c7e3ea16a05a9f325 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c4c757b4a4b890970 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c4c757b4a4b890970 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c4eb5dca80a53bb7d) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e3ea16a05a9f325.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c4c757b4a4b890970 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbc5b87243f0c3100 : PortOrder.Rule (edge c7e3ea16a05a9f325) :=
  PortOrder.labelled c7e3ea16a05a9f325 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 16 1 13 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e3ea16a05a9f325.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7e257a7c2a346067 : PortOrder.Rule (edge c7e3ea16a05a9f325) :=
  PortOrder.labelled c7e3ea16a05a9f325 (PortOrder.four 4 1 11 0) (PortOrder.four 4 1 12 0) (PortOrder.four 15 16 12 0)
    (PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c61ee255d802d8d2c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e3ea16a05a9f325.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c61ee255d802d8d2c e.1) (c61ee255d802d8d2c e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c828b4758cc7fa3f3 : PortOrder.Rule (edge c31ac2c37d6ac853f) :=
  PortOrder.labelled c31ac2c37d6ac853f (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cab8bd1161f93f598 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cab8bd1161f93f598 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cc60ab7e623888e10) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c31ac2c37d6ac853f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cab8bd1161f93f598 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca02b34a849053fbf : PortOrder.Rule (edge c31ac2c37d6ac853f) :=
  PortOrder.labelled c31ac2c37d6ac853f (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 17 1 13 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c31ac2c37d6ac853f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9993778543a159e4 : PortOrder.Rule (edge c31ac2c37d6ac853f) :=
  PortOrder.labelled c31ac2c37d6ac853f (PortOrder.four 5 1 11 0) (PortOrder.four 5 1 12 0) (PortOrder.four 16 17 12 0)
    (PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c3eac7d81e22cfc6b) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c11e4c3cd0b5da182 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c31ac2c37d6ac853f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c23c160a343dda29e c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c11e4c3cd0b5da182 e.1) (c11e4c3cd0b5da182 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb746237f0c9bfafc : PortOrder.Rule (edge c36a05799f8af034a) :=
  PortOrder.labelled c36a05799f8af034a (PortOrder.four 0 3 15 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ccf971bfb59863466 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ccf971bfb59863466 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c610f3aa905c9b71a) (by exact @c7227043c9b76d235))
    c1e7029b8b6f772ac (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36a05799f8af034a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ccf971bfb59863466 c506505ea77394bb5) p)) (c1e7029b8b6f772ac e.1) (c1e7029b8b6f772ac e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc81ba282377d6b54 : PortOrder.Rule (edge c36a05799f8af034a) :=
  PortOrder.labelled c36a05799f8af034a (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 18 1 13 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36a05799f8af034a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c69ecede1935ebb3e : PortOrder.Rule (edge c36a05799f8af034a) :=
  PortOrder.labelled c36a05799f8af034a (PortOrder.four 6 1 11 0) (PortOrder.four 6 1 12 0) (PortOrder.four 17 18 12 0)
    (PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c3ce7e2d578d5b7e1) (by exact @cd06fbaed28e3fe49) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    c913a2e4418512693 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36a05799f8af034a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c610b7f39ce6e06a1 c4781a4657d72e7b6 c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (c913a2e4418512693 e.1) (c913a2e4418512693 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2d73fe72e62e916c : PortOrder.Rule (edge c5108fa62476d9ef1) :=
  PortOrder.labelled c5108fa62476d9ef1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 17 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7ce4e932cde5c2a2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7ce4e932cde5c2a2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c93ea7e78d67a030c) (by exact @c7227043c9b76d235))
    c523bcb583efe6e79 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5108fa62476d9ef1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7ce4e932cde5c2a2 c506505ea77394bb5) p)) (c523bcb583efe6e79 e.1) (c523bcb583efe6e79 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4e02678e3a178f52 : PortOrder.Rule (edge c5108fa62476d9ef1) :=
  PortOrder.labelled c5108fa62476d9ef1 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5108fa62476d9ef1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cae97e7647d159989 : PortOrder.Rule (edge c5108fa62476d9ef1) :=
  PortOrder.labelled c5108fa62476d9ef1 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5108fa62476d9ef1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc2e55559d2dfb889 : PortOrder.Rule (edge c4d9d7ed7338ec89b) :=
  PortOrder.labelled c4d9d7ed7338ec89b (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c030c6f6d42f96447 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c030c6f6d42f96447 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c699152a36c14553b) (by exact @c7227043c9b76d235))
    c49838959c362d31c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4d9d7ed7338ec89b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c030c6f6d42f96447 c506505ea77394bb5) p)) (c49838959c362d31c e.1) (c49838959c362d31c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5c10e75a9b21f920 : PortOrder.Rule (edge c4d9d7ed7338ec89b) :=
  PortOrder.labelled c4d9d7ed7338ec89b (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4d9d7ed7338ec89b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9880f59b7a899a09 : PortOrder.Rule (edge c4d9d7ed7338ec89b) :=
  PortOrder.labelled c4d9d7ed7338ec89b (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @caecac339c1a754e0) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4d9d7ed7338ec89b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c9a9ffac3466fd3f2 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7396977415dbb2e9 : Rule (edge ccc55664eacb38772) :=
  labelled_rule ccc55664eacb38772 c57545d6092e75018 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cc50b40f9c834c317) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfcd656becfbe12e9 : Rule (edge c13fd9203f90fa403) :=
  labelled_rule c13fd9203f90fa403 c60838ae72412fa25 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c44b95c147e37d1f4) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ccd6559acad84e7db : PortOrder.Rule (edge cf31b458e047b7e7c) :=
  PortOrder.labelled cf31b458e047b7e7c (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf31b458e047b7e7c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb88af4aa7e2d0d5f : PortOrder.Rule (edge c459ffd3300f72610) :=
  PortOrder.labelled c459ffd3300f72610 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c459ffd3300f72610.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfb8c330df31d7a9b : PortOrder.Rule (edge cbce4904b41651f2e) :=
  PortOrder.labelled cbce4904b41651f2e (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbce4904b41651f2e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c25f391dc4708d51b : PortOrder.Rule (edge cd62465fd618a8135) :=
  PortOrder.labelled cd62465fd618a8135 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd62465fd618a8135.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cfc7a388ca8ac52e7 : PortOrder.Rule (edge c0b76f448348509a7) :=
  PortOrder.labelled c0b76f448348509a7 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0b76f448348509a7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c468a1e69b14aed89 : PortOrder.Rule (edge cd0c567b2e5d8b120) :=
  PortOrder.labelled cd0c567b2e5d8b120 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd0c567b2e5d8b120.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c40fdcb80e8290752 : PortOrder.Rule (edge c36314be56476f198) :=
  PortOrder.labelled c36314be56476f198 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36314be56476f198.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c13f23cee55b5a4bf : PortOrder.Rule (edge c4fd2893593c2df34) :=
  PortOrder.labelled c4fd2893593c2df34 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 12 0) (PortOrder.four 0 20 12 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c31a0fc80055f1b21 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4fd2893593c2df34.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c31a0fc80055f1b21 e.1) (c31a0fc80055f1b21 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cd34ceaabb493044f : Rule (edge c055d5a50e0061a7d) :=
  labelled_rule c055d5a50e0061a7d cfcbd6fdf833907cd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cfde4c2518f8cb872) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c84f96061114752da : Universal (edge ca57ea8d02cee7ab7) 16 :=
  ScoreSeed.by_scores ([ce5be54ae1a38db38, c70c014e40c336485] : List (Rule (edge ca57ea8d02cee7ab7))).get 16 7 9 (by decide) (PortOrder.turn_middle (D:=edge ca57ea8d02cee7ab7) (E:=edge c25e990ea1219471b) (by decide) c683ccdc9c0e613fb (by decide))

def c1bcbf6a56861c51c : Rule (edge ca5a0400fcc0e3d42) :=
  labelled_rule ca5a0400fcc0e3d42 c23c160a343dda29e c27421a4b97358ed8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c354b5518abf356b8) (by decide) (by decide)

theorem c2c3fae8beba8d39b : Universal (edge c524a28e2e4aa347f) 20 :=
  combine_pieces c524a28e2e4aa347f c996d5186ea5eed9c c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c8ce0f14fe5304bbf) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd3fad070353da459 : Rule (edge c8151c20f6c22c3b6) :=
  labelled_rule c8151c20f6c22c3b6 c610b7f39ce6e06a1 c27421a4b97358ed8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c354b5518abf356b8) (by decide) (by decide)

theorem c7021b9e7e661274d : Universal (edge c6c93d85448035632) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6c93d85448035632))).get ([c3204721b60c74d71] : List (PortOrder.Rule (edge c6c93d85448035632))).get 38 19 (by decide) (by decide) (by decide)

noncomputable def cab502fcf24a36aa3 : PortOrder.Rule (edge cbebe078aa181b900) :=
  PortOrder.labelled cbebe078aa181b900 (PortOrder.four 0 2 17 0) (PortOrder.four 0 2 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c179338dac11878df c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c179338dac11878df c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c4d80ca1b56f27e69) (by exact @c7227043c9b76d235))
    cd65473bb055b3354 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbebe078aa181b900.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c179338dac11878df c506505ea77394bb5) p)) (cd65473bb055b3354 e.1) (cd65473bb055b3354 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c13321fbab14bc91b : Universal (edge cd99f378f1d2bd15b) 13 :=
  LeafCertificates.relabel cd99f378f1d2bd15b ce08d0261aee4e68d ([0, 1, 2, 3, 4, 8, 9, 10, 11, 6, 5, 7, 12]).get false (by decide) (by decide) (by exact @cbb9092c6787bb02b) (by decide)

def cac72c1a2964912a2 : Rule (edge cd8f814d2fd1827e3) :=
  labelled_rule cd8f814d2fd1827e3 c1b5915b8b0dbf27e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c840c6013af2b8d87) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca0b7332d1214adc7 : Rule (edge c710094857df83c66) :=
  labelled_rule c710094857df83c66 cd43aedaa935ddbf3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c8104ea7589a3aa44) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c015c0e56f7df92f1 : Rule (edge c4ce9c0f27587c0e0) :=
  labelled_rule c4ce9c0f27587c0e0 c6908af8c87dfe9b6 c130e03f89ddf4a98 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @c6e7b3cecd39ae76b) (by decide) (by decide)

theorem c669e9f73cd422065 : Universal (edge cfc80ee7f58354a88) 22 :=
  combine_pieces cfc80ee7f58354a88 c27421a4b97358ed8 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c354b5518abf356b8) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c3f9d84271a893a1d : Universal (edge c0955f2d8aa7853cf) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0955f2d8aa7853cf))).get ([cca8afbce52f910c6] : List (PortOrder.Rule (edge c0955f2d8aa7853cf))).get 38 19 (by decide) (by decide) (by decide)

def ce106ce9dedd77420 : Rule (edge c39c22d39af488b2e) :=
  labelled_rule c39c22d39af488b2e c4843ae8dfcca148a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cbf14aa5e7bf89d0f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3e66dc630f793388 : Rule (edge c39c22d39af488b2e) :=
  labelled_rule c39c22d39af488b2e c6908af8c87dfe9b6 c488917f470c49eef ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @cf3b5856abe90384d) (by decide) (by decide)

noncomputable def c4dd2bb25498c5464 : PortOrder.Rule (edge c2572dbfed031dcd9) :=
  PortOrder.labelled c2572dbfed031dcd9 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2572dbfed031dcd9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c059653578021f451 : PortOrder.Rule (edge c2572dbfed031dcd9) :=
  PortOrder.labelled c2572dbfed031dcd9 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2572dbfed031dcd9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c1eaacc00c857e847 : Universal (edge c15d7ad179ad51b12) 20 :=
  by_window ([c1edb8c98fb6a6d76, c692cb8f4af47250c] : List (Rule (edge c15d7ad179ad51b12))).get 20 0 10 (by decide) (by decide)

noncomputable def c66638513c54c22ff : PortOrder.Rule (edge c61f93bbdb1102c26) :=
  PortOrder.labelled c61f93bbdb1102c26 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c61f93bbdb1102c26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ced5c9840f79193ba : PortOrder.Rule (edge c61f93bbdb1102c26) :=
  PortOrder.labelled c61f93bbdb1102c26 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c61f93bbdb1102c26.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c48383c9036173fcc : Rule (edge c0f4d735e87830fcd) :=
  labelled_rule c0f4d735e87830fcd cd4981e77df3fc430 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c5b846ffa96db23cb) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cd20f6f47c47f9f51 : PortOrder.Rule (edge ca8b4e0829b208f73) :=
  PortOrder.labelled ca8b4e0829b208f73 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 3 17 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8b4e0829b208f73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c76227a3ae1bcb623 : PortOrder.Rule (edge ca8b4e0829b208f73) :=
  PortOrder.labelled ca8b4e0829b208f73 (PortOrder.four 3 3 11 0) (PortOrder.four 3 3 12 0) (PortOrder.four 17 3 15 0)
    (PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c23283b870e88006f) (by exact @c0f259cd58eac3af3) (by exact @c7227043c9b76d235))
    c528220dafdd705b4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8b4e0829b208f73.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c333a878e83ea8d96 cb96d04c91d2cd4c4 c506505ea77394bb5) p)) (c528220dafdd705b4 e.1) (c528220dafdd705b4 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c74b31367b535e948 : Rule (edge c625e8cfaee36c67e) :=
  labelled_rule c625e8cfaee36c67e c101bd48c233244d3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c43ebbcadf48fa300 : Universal (edge c16b81b85ff11cbcd) 12 :=
  by_window ([c135956bb6d714647, cb218424a9e131eee] : List (Rule (edge c16b81b85ff11cbcd))).get 12 0 5 (by decide) (by decide)

def cd48e48f485222c79 : Rule (edge ce9c86f6b933aae77) :=
  labelled_rule ce9c86f6b933aae77 c56b9ebda177a636f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c6754e3b4bf58aa0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7b3c4c578e24f5c0 : Rule (edge c41225ceebaf495c5) :=
  labelled_rule c41225ceebaf495c5 c759e0ebbcbe4d842 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @ceed877c3e68269ee) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c70d4f8845797b235 : PortOrder.Rule (edge cab55b8f54549bfe3) :=
  PortOrder.labelled cab55b8f54549bfe3 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 12 0) (PortOrder.four 0 13 12 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    c531c027d94acf022 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cab55b8f54549bfe3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) p)) (c531c027d94acf022 e.1) (c531c027d94acf022 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c007664cf48a52750 : PortOrder.Rule (edge c199ff3b3ec9f06ff) :=
  PortOrder.labelled c199ff3b3ec9f06ff (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    c1b3d594a1b30801c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c199ff3b3ec9f06ff.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c101bd48c233244d3 c506505ea77394bb5) p)) (c1b3d594a1b30801c e.1) (c1b3d594a1b30801c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc141f9d053011371 : PortOrder.Rule (edge c9a882bcee27764b9) :=
  PortOrder.labelled c9a882bcee27764b9 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    c8abeb03f576e4c7f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a882bcee27764b9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c101bd48c233244d3 c506505ea77394bb5) p)) (c8abeb03f576e4c7f e.1) (c8abeb03f576e4c7f e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c70aed3b692c89a27 : PortOrder.Rule (edge c7a197c2009ac7b01) :=
  PortOrder.labelled c7a197c2009ac7b01 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 12 0) (PortOrder.four 0 16 12 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cfe6bbc7d8fc3fac3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7a197c2009ac7b01.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c101bd48c233244d3 c506505ea77394bb5) p)) (cfe6bbc7d8fc3fac3 e.1) (cfe6bbc7d8fc3fac3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2fb274a90a82b224 : PortOrder.Rule (edge ceed7acd24c732993) :=
  PortOrder.labelled ceed7acd24c732993 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 12 0) (PortOrder.four 0 17 12 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    c6dcf9a0bfb8d3976 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceed7acd24c732993.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c101bd48c233244d3 c506505ea77394bb5) p)) (c6dcf9a0bfb8d3976 e.1) (c6dcf9a0bfb8d3976 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c31929cfd1db3216b : PortOrder.Rule (edge cd5cbe2a554f63dea) :=
  PortOrder.labelled cd5cbe2a554f63dea (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 12 0) (PortOrder.four 0 18 12 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cd72ff784ee63a2fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd5cbe2a554f63dea.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c101bd48c233244d3 c506505ea77394bb5) p)) (cd72ff784ee63a2fb e.1) (cd72ff784ee63a2fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c9f5b0981a21cd5d8 : PortOrder.Rule (edge c258bb2c5a01a79c6) :=
  PortOrder.labelled c258bb2c5a01a79c6 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 12 0) (PortOrder.four 0 19 12 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c101bd48c233244d3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    ca40f81f31c681bb9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c258bb2c5a01a79c6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c101bd48c233244d3 c506505ea77394bb5) p)) (ca40f81f31c681bb9 e.1) (ca40f81f31c681bb9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7e2291c6d73a5743 : Rule (edge c1e055d53d2b30aed) :=
  labelled_rule c1e055d53d2b30aed c93fd40d871ae5207 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @ca947c01531931cb8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cccace55bda14ce51 : Universal (edge cb39c149d18c4216b) 16 :=
  combine_pieces cb39c149d18c4216b c5db17977e89b8b95 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @ccc5c88ae73ef2872) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1e37ead981349ccd : Rule (edge c10e8de37162024e6) :=
  labelled_rule c10e8de37162024e6 c318e866e782d32cc cfa122af219690bfc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @cf90edb6c78a2e02f) (by decide) (by decide)

theorem c9d61d3dd4557f02e : Universal (edge c54f7c4d6ea5a0e5c) 20 :=
  by_window ([ce7cdaf7005b4a3b8, c811acf3627292ee4] : List (Rule (edge c54f7c4d6ea5a0e5c))).get 20 6 0 (by decide) (by decide)

theorem cfca8c0e6f8d2a878 : Universal (edge cc93bf64cf78f0ee3) 20 :=
  combine_pieces cc93bf64cf78f0ee3 c014a5221047c15a2 c101bd48c233244d3 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 0, .inl 1, .inl 2, .inl 3, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 12 (by exact @cc8b27ec988f3f5f0) (by exact @c974b033dd3aec954) (by decide) (by decide)

noncomputable def cc203240742e83744 : PortOrder.Rule (edge c534d56bb2cc83ab0) :=
  PortOrder.labelled c534d56bb2cc83ab0 (PortOrder.four 3 0 15 0) (PortOrder.four 4 0 16 0) (PortOrder.four 19 0 16 0)
    (PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c70bb96f41f680755 c506505ea77394bb5) (PortOrder.four_bounds c6908af8c87dfe9b6 c506505ea77394bb5 c70bb96f41f680755 c506505ea77394bb5 (by exact @cad6b16d14ebaaee9) (by exact @c7227043c9b76d235) (by exact @ca2aa471f4f5eee1a) (by exact @c7227043c9b76d235))
    c160dd9971e538aeb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c534d56bb2cc83ab0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c6908af8c87dfe9b6 c506505ea77394bb5 c70bb96f41f680755 c506505ea77394bb5) p)) (c160dd9971e538aeb e.1) (c160dd9971e538aeb e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cecfdbc2b2e65e517 : Universal (edge c4866b5af3520c713) 13 :=
  LeafCertificates.relabel c4866b5af3520c713 c5b2bc6372331b1a8 ([0, 1, 2, 3, 4, 8, 9, 10, 11, 6, 5, 7, 12]).get false (by decide) (by decide) (by exact @c90b39cc0030f6ee6) (by decide)

def cc0e864811e5470ff : Rule (edge caa3a0658c6c9e5c6) :=
  labelled_rule caa3a0658c6c9e5c6 c506505ea77394bb5 c3ff13f48ddb14382 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc9a42f386be72fb1) (by decide) (by decide)

def cd5b88a5bbc89e8cd : Rule (edge c927c0065326ba95a) :=
  labelled_rule c927c0065326ba95a ca9694499bbe3f2cf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c4af650b95a53ef3f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cba53e8a738d42cf8 : Rule (edge cff0e4ea03c999948) :=
  labelled_rule cff0e4ea03c999948 c506505ea77394bb5 cdcfa815dbd197dde ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c78f9026e93843909) (by decide) (by decide)

theorem c8ddd40d0444fd83a : Universal (edge ca58c8348c1769635) 20 :=
  combine_pieces ca58c8348c1769635 c98e11da9736924cf c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c18801f2abf17d6b9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5e559639fde11576 : Rule (edge c954773d68d0ad53f) :=
  labelled_rule c954773d68d0ad53f c6cb6a153f72e3496 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @ceb72e52793973f9c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc31111b9ea7795d0 : Rule (edge caf613700b0898579) :=
  labelled_rule caf613700b0898579 c333a878e83ea8d96 cf9bbe09a6b85e423 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @ca70efd96aca7caae) (by decide) (by decide)

theorem cdfd004c6664c7d01 : Universal (edge c86143e4ea97c59c4) 12 :=
  ScoreSeed.by_scores ([cbfce90d7e0190e59, c9b83805d641727d4, cd3921ea33145537f] : List (Rule (edge c86143e4ea97c59c4))).get 12 4 6 (by decide) (PortOrder.turn_middle (D:=edge c86143e4ea97c59c4) (E:=edge c5647075736070255) (by decide) ca392a99fb1a88fbd (by decide))

noncomputable def c037f4e618888f77d : PortOrder.Rule (edge c384e2abd668bb51a) :=
  PortOrder.labelled c384e2abd668bb51a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c384e2abd668bb51a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7a9b8c1243db6162 : PortOrder.Rule (edge c384e2abd668bb51a) :=
  PortOrder.labelled c384e2abd668bb51a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cf31d3ac2b18eca61 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c384e2abd668bb51a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) p)) (cf31d3ac2b18eca61 e.1) (cf31d3ac2b18eca61 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c0a81de873aa1758b : Rule (edge cb0f968c60096dc3f) :=
  labelled_rule cb0f968c60096dc3f c4038fb9b25c265fd cf9bbe09a6b85e423 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @ca70efd96aca7caae) (by decide) (by decide)

noncomputable def cbd83f33c5cdfb840 : PortOrder.Rule (edge c72611dad44f4ea13) :=
  PortOrder.labelled c72611dad44f4ea13 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 4 17 16 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c72611dad44f4ea13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cca0f75810b7190fb : PortOrder.Rule (edge c72611dad44f4ea13) :=
  PortOrder.labelled c72611dad44f4ea13 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 12 0) (PortOrder.four 17 2 14 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @c974b033dd3aec954) (by exact @c7227043c9b76d235))
    cac54760dc6628a49 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c72611dad44f4ea13.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c101bd48c233244d3 c506505ea77394bb5) p)) (cac54760dc6628a49 e.1) (cac54760dc6628a49 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca1825ae1761c62dd : Universal (edge c2334b79d0a71fe0c) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2334b79d0a71fe0c))).get ([cf5e3e03a37fc645f] : List (PortOrder.Rule (edge c2334b79d0a71fe0c))).get 30 15 (by decide) (by decide) (by decide)

theorem cbc594700df488831 : Universal (edge c00e1701ce8e9c6b8) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c00e1701ce8e9c6b8))).get ([c3df23b538dd0d756] : List (PortOrder.Rule (edge c00e1701ce8e9c6b8))).get 32 16 (by decide) (by decide) (by decide)

theorem c7c0eb73d163e0cbf : Universal (edge cac86e9cb0005fbd9) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cac86e9cb0005fbd9))).get ([c9cb8f187ef411763] : List (PortOrder.Rule (edge cac86e9cb0005fbd9))).get 34 17 (by decide) (by decide) (by decide)

theorem cf4a0169d9306cce5 : Universal (edge c66793f44eb0a246f) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c66793f44eb0a246f))).get ([cccb440a3969bd9c6] : List (PortOrder.Rule (edge c66793f44eb0a246f))).get 36 18 (by decide) (by decide) (by decide)

theorem cb4e9c2090801b247 : Universal (edge c6c1ad6df8939650b) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6c1ad6df8939650b))).get ([cd21574b1c3cb2432] : List (PortOrder.Rule (edge c6c1ad6df8939650b))).get 38 19 (by decide) (by decide) (by decide)

theorem c3bd3ca891828765a : Universal (edge ccc57f881f04b1e5b) 22 :=
  combine_pieces ccc57f881f04b1e5b c636f4c9ca02a77ed c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @ce5ce62fe9a40ba57) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c0a7d1e9f6eb81c78 : Universal (edge c1c77d519a219fc1c) 22 :=
  combine_pieces c1c77d519a219fc1c c636f4c9ca02a77ed c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @ce5ce62fe9a40ba57) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def c126e1feca7990c28 : Rule (edge c914bbc9e85c7e057) :=
  labelled_rule c914bbc9e85c7e057 c3e2bf66ed6b41059 cb3ea87e2ae84f397 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem cf41799437def836f : Universal (edge c2b30ac6118967297) 29 :=
  ScoreSeed.by_scores ([ce1e892674ba2e42a, c0f575854170c5c09] : List (Rule (edge c2b30ac6118967297))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge c2b30ac6118967297) (E:=edge c2ed5ee2282c41486) (by decide) c2fbf05f4dccaac91 (by decide))

theorem ca016778482096975 : Universal (edge c77ac2809cbe96e8c) 19 :=
  combine_pieces c77ac2809cbe96e8c c219548f665b0264b c7f3268912eff58f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 14 (by exact @c87f355a3fb1d1188) (by exact @cbe5a0e2f3ec4d0cd) (by decide) (by decide)

theorem c660105d5afedfeeb : Universal (edge c93f6191c9591cf32) 20 :=
  by_window ([c36a8b37e8c617204, c07a40e904cd21057, cc2b7a8ede56cc274] : List (Rule (edge c93f6191c9591cf32))).get 20 0 10 (by decide) (by decide)

theorem c4fd629991f85cd43 : Universal (edge c74b5ed804456a38f) 22 :=
  by_window ([cdb7cb31134cfd4de, c45ce4b2c61726806, cebe98f2ba1780983] : List (Rule (edge c74b5ed804456a38f))).get 22 0 10 (by decide) (by decide)

theorem c71c2a18b93cef920 : Universal (edge c8a1b5bad1b634a13) 24 :=
  by_window ([ca94c17d2b4c39ea3, cebaa32162cf81150] : List (Rule (edge c8a1b5bad1b634a13))).get 24 0 12 (by decide) (by decide)

def ca967f858cd5047ba : Rule (edge cf444714d7427b2cd) :=
  labelled_rule cf444714d7427b2cd c610b7f39ce6e06a1 c636f4c9ca02a77ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @ce5ce62fe9a40ba57) (by decide) (by decide)

theorem c136649e23e3596aa : Universal (edge c9a46437df0434cf7) 16 :=
  combine_pieces c9a46437df0434cf7 c5f2da4e15b509d7d caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c826d99fbd1d1a0e7) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c00c1026761853b25 : Rule (edge ce9c6d8355c729772) :=
  labelled_rule ce9c6d8355c729772 c8fc51f7eb37c7936 c636f4c9ca02a77ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @ce5ce62fe9a40ba57) (by decide) (by decide)

theorem c0f4496f7bb422c31 : Universal (edge ce26c84790bec156a) 23 :=
  combine_pieces ce26c84790bec156a c0c45fca790d3561d c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c93ef76c701161984) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

def caa27a2c25faa1ed2 : Rule (edge c70c0a15286025d90) :=
  labelled_rule c70c0a15286025d90 c0ac2352b3caf5ecb c636f4c9ca02a77ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @ce5ce62fe9a40ba57) (by decide) (by decide)

noncomputable def cbfa339903069ca2f : PortOrder.Rule (edge c468024a1b1b4fc44) :=
  PortOrder.labelled c468024a1b1b4fc44 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cb5004d0e26c0b498 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 cb5004d0e26c0b498 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c5e12351aeadbf0fd) (by exact @c7227043c9b76d235))
    c41c768763ae537f0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c468024a1b1b4fc44.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 cb5004d0e26c0b498 c506505ea77394bb5) p)) (c41c768763ae537f0 e.1) (c41c768763ae537f0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c23818831eefc48e9 : Rule (edge c253f31ce6ef0f941) :=
  labelled_rule c253f31ce6ef0f941 c506505ea77394bb5 ca476cb822cd05a11 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c3e14dbcaadc6fa16) (by decide) (by decide)

theorem c12181635d0328a10 : Universal (edge cf6b91d94f78411c4) 13 :=
  LeafCertificates.relabel cf6b91d94f78411c4 cbdae09f5d23f3daf ([1, 0, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @cff8143666cda583a) (by decide)

def cf707985890d2ff98 : Rule (edge c01c10b7e4813b429) :=
  labelled_rule c01c10b7e4813b429 c506505ea77394bb5 cc8fea9abce173df2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb9f710a21228558b) (by decide) (by decide)

theorem cfb0cd4a0ea418513 : Universal (edge cda88cb8959124a71) 15 :=
  LeafCertificates.relabel cda88cb8959124a71 cb437ef57cee460c9 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c609b95e552e7cf4d) (by decide)

theorem c77a94830fcdef022 : Universal (edge cff9a04aa56934c0a) 12 :=
  combine_pieces cff9a04aa56934c0a c08567c98f7f04e6e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0]).get
    12 1 (by exact @c230406ece02a3963) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c4ee35e5d484a4b84 : Universal (edge c93ec1b9d1faec05c) 16 :=
  combine_pieces c93ec1b9d1faec05c cfe84d1ea04da0720 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 6 (by exact @c137a8c0415131e25) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c50b1b1c91b3a00df : Rule (edge c0abd93bae20e6637) :=
  labelled_rule c0abd93bae20e6637 c610b7f39ce6e06a1 c133c5004b6e804b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c56adaf99a1375e5a) (by decide) (by decide)

theorem c90980efd5d5717a5 : Universal (edge c4ff3a3f32d4799cc) 23 :=
  combine_pieces c4ff3a3f32d4799cc ca2bb61f200a52868 c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c78fb8be97969d509) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

def c66fc13d68d4aca86 : Rule (edge c56345f2aa93386eb) :=
  labelled_rule c56345f2aa93386eb c8fc51f7eb37c7936 c133c5004b6e804b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @c56adaf99a1375e5a) (by decide) (by decide)

def cd67759b62e433a6b : Rule (edge c3bbf7220ee15116a) :=
  labelled_rule c3bbf7220ee15116a c950e2680d78b690a cb3ea87e2ae84f397 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @cddde28e3ed9fe680) (by decide) (by decide)

theorem c115db40e65e5b903 : Universal (edge c04ca37895f2855b2) 22 :=
  combine_pieces c04ca37895f2855b2 c636f4c9ca02a77ed c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @ce5ce62fe9a40ba57) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5b53d9515cffeb58 : Universal (edge cdc8fedcc63362f25) 21 :=
  combine_pieces cdc8fedcc63362f25 cc4135d9009cb13bf c85e6f08a325808bb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c392f4e6c11198586) (by exact @c7c8eb2f561e593d9) (by decide) (by decide)

def c35b76923dbbf638f : Rule (edge ce607f6107a187d08) :=
  labelled_rule ce607f6107a187d08 c506505ea77394bb5 c3815394694db80d3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c61504ea30993b09c) (by decide) (by decide)

theorem c4d1637ea5e510f31 : Universal (edge c2c72351780c25c00) 16 :=
  combine_pieces c2c72351780c25c00 cc4135d9009cb13bf c219548f665b0264b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c392f4e6c11198586) (by exact @c87f355a3fb1d1188) (by decide) (by decide)

theorem cdf6dd140de5ee8ce : Universal (edge c561c0498e6696e9f) 12 :=
  combine_pieces c561c0498e6696e9f c08567c98f7f04e6e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1]).get
    12 2 (by exact @c230406ece02a3963) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd509f85870b0e05d : Rule (edge cb870b208b03000f2) :=
  labelled_rule cb870b208b03000f2 cd246813b55ee4f06 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c5440e80895af2edc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7dfec49714862224 : Rule (edge c39ba9d154ddb6f02) :=
  labelled_rule c39ba9d154ddb6f02 c07a996e0c5cab6c1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @cdec4b43fead5f1ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ceac4cae7b7dbc991 : Universal (edge c025c9cb524cf568c) 12 :=
  combine_pieces c025c9cb524cf568c c08567c98f7f04e6e c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @c230406ece02a3963) (by exact @c23283b870e88006f) (by decide) (by decide)

noncomputable def cf21982258bfcbc34 : PortOrder.Rule (edge cc176c337dcb6293d) :=
  PortOrder.labelled cc176c337dcb6293d (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c458a92dd1a28a6fa c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c458a92dd1a28a6fa c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c44a3d148f51983e6) (by exact @c7227043c9b76d235))
    cf150335a12a936fe (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc176c337dcb6293d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c458a92dd1a28a6fa c506505ea77394bb5) p)) (cf150335a12a936fe e.1) (cf150335a12a936fe e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5231c51108c5db20 : Universal (edge c463026ed5cb0cb0d) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c463026ed5cb0cb0d))).get ([cb568d3f4ae0ee0d6] : List (PortOrder.Rule (edge c463026ed5cb0cb0d))).get 32 16 (by decide) (by decide) (by decide)

theorem c00ec6bd09ad1b2fa : Universal (edge ca3b6859947047d70) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca3b6859947047d70))).get ([ce01acc9ffbfedaa4] : List (PortOrder.Rule (edge ca3b6859947047d70))).get 34 17 (by decide) (by decide) (by decide)

theorem c1c2a9038f5fe668c : Universal (edge cb0155da1bc6b8b53) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb0155da1bc6b8b53))).get ([ce6c044ad092c44e2] : List (PortOrder.Rule (edge cb0155da1bc6b8b53))).get 36 18 (by decide) (by decide) (by decide)

theorem c227fbf3dfd5d72a0 : Universal (edge cafdbc4a3f3bebe1f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cafdbc4a3f3bebe1f))).get ([c40bb0a977ae74a7e] : List (PortOrder.Rule (edge cafdbc4a3f3bebe1f))).get 38 19 (by decide) (by decide) (by decide)

theorem ce9ff7fdc03c26932 : Universal (edge c879425d2c86e6203) 22 :=
  combine_pieces c879425d2c86e6203 c2737c131aef2ca3e c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c9f6ed4013f9e3745) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c72c1bd8d5ba63f5c : Rule (edge cbb980ef19fedfc77) :=
  labelled_rule cbb980ef19fedfc77 c2173d6f991883e70 c64498b3345987135 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c6290933465a6f154 : Universal (edge cbea4825b9371fd59) 22 :=
  combine_pieces cbea4825b9371fd59 c2737c131aef2ca3e c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c9f6ed4013f9e3745) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def c941b11ebdf7133e6 : Rule (edge ca268bdedab661bf2) :=
  labelled_rule ca268bdedab661bf2 c3e2bf66ed6b41059 c64498b3345987135 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem cd2c49110e7b63bc4 : Universal (edge c66783f5f4c42eef8) 17 :=
  by_window ([c15c3be8a907b1bbd, c4c32abcc74cb8fac] : List (Rule (edge c66783f5f4c42eef8))).get 17 0 8 (by decide) (by decide)

theorem ca1476362a68807b3 : Universal (edge c981ccf7f044941cb) 12 :=
  combine_pieces c981ccf7f044941cb c4d5763c17e694970 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 4 (by exact @c5d47bae03d533f18) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c293b26f6b9720dcc : Universal (edge c70dcc48ed9a2b053) 19 :=
  combine_pieces c70dcc48ed9a2b053 c219548f665b0264b c9944ac2178b4f847 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 14 (by exact @c87f355a3fb1d1188) (by exact @c6a7818f28b6d8171) (by decide) (by decide)

theorem c78bd6c65868c80a6 : Universal (edge caf0692aefd25eecc) 14 :=
  combine_pieces caf0692aefd25eecc ca8b6a3cbbdf3cb93 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 4 (by exact @ceab3c2c9dd31e21a) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c2f90ff81ae129edb : Rule (edge cccfb047d632c51ee) :=
  labelled_rule cccfb047d632c51ee c7517c4eb6b9365ab c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5]).get
    10 20 (by exact @c33502228f278a7e3) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c10920d3b383e7c8f : Universal (edge c6f3f9a7a2019a292) 16 :=
  combine_pieces c6f3f9a7a2019a292 c7efa76190f4c6625 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @c107925af39f77ddb) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb9d9e87231a66b02 : Rule (edge cd3c6c5558284406d) :=
  labelled_rule cd3c6c5558284406d c69d8d0d152c89ee5 c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c775493815b37bd7e : Universal (edge cdf95ba275e4fbecb) 18 :=
  combine_pieces cdf95ba275e4fbecb ccd7727f233932711 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @c40d5028de3192111) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c2e827ad9c5337263 : Rule (edge c21b6e05bc4734963) :=
  labelled_rule c21b6e05bc4734963 ca7041f2c8a3cbc40 c5f2da4e15b509d7d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    6 16 (by exact @c7ef576e8d13563da) (by exact @c826d99fbd1d1a0e7) (by decide) (by decide)

def c209359a86ebdab5d : Rule (edge c49a51d1dc52b9e09) :=
  labelled_rule c49a51d1dc52b9e09 c014a5221047c15a2 c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

def c2e5c68ff295a2c7c : Rule (edge c49a51d1dc52b9e09) :=
  labelled_rule c49a51d1dc52b9e09 c8fc51f7eb37c7936 c2737c131aef2ca3e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c9f6ed4013f9e3745) (by decide) (by decide)

theorem cbf8242300ae5db7f : Universal (edge cc674ab95c26eafe7) 23 :=
  combine_pieces cc674ab95c26eafe7 c0c45fca790d3561d c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c93ef76c701161984) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

def ccc1e513320f9c7e3 : Rule (edge c332876c96446f223) :=
  labelled_rule c332876c96446f223 c0ac2352b3caf5ecb c2737c131aef2ca3e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c9f6ed4013f9e3745) (by decide) (by decide)

def c0e02be488fb39dfb : Rule (edge c332876c96446f223) :=
  labelled_rule c332876c96446f223 cc41115d31640a09c c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c571dfc536c9051bf : Universal (edge c773c825aa57c60fb) 12 :=
  combine_pieces c773c825aa57c60fb c6a2a73cc69847c07 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 4 (by exact @cd2ff7aa977527d65) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c4a6b0b213bca19cb : Universal (edge cee93b4383e5c7251) 19 :=
  combine_pieces cee93b4383e5c7251 c219548f665b0264b c8702f561bd7061e8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inl 4, .inr 10]).get
    8 14 (by exact @c87f355a3fb1d1188) (by exact @cd23c15360c1bcce5) (by decide) (by decide)

def c015d8066201f3009 : Rule (edge c16e70198f1d4e3df) :=
  labelled_rule c16e70198f1d4e3df c7ee418bb889beef0 c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @cb03968306f208b9c) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem cb9a05cd61b09ccbb : Universal (edge c65bbe1704e04d78c) 17 :=
  combine_pieces c65bbe1704e04d78c c82ad8bd9e11363d3 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @cfe7e20a02d803e6b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c32d304a01009cedd : Rule (edge cf5e872a498fe2c5d) :=
  labelled_rule cf5e872a498fe2c5d c7f27ef9b1f26ba5f c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c6b237a76da9572a6 : Universal (edge ca74f2467ccadeb37) 23 :=
  combine_pieces ca74f2467ccadeb37 ca2bb61f200a52868 c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 13 (by exact @c78fb8be97969d509) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

def c6d99ea06716d4f56 : Rule (edge c4ce75da3f0864a8c) :=
  labelled_rule c4ce75da3f0864a8c c950e2680d78b690a c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c31162f7419fe1d7a : Universal (edge cfb2c9c3bc149b3bc) 22 :=
  combine_pieces cfb2c9c3bc149b3bc c2737c131aef2ca3e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c9f6ed4013f9e3745) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem ca467686bf1b0ca7b : Universal (edge c0f0cc9eefcd1a0b6) 15 :=
  LeafCertificates.relabel c0f0cc9eefcd1a0b6 c5a3499e888d95d33 ([3, 2, 1, 0, 4, 7, 6, 5, 10, 11, 8, 9]).get true (by decide) (by decide) (by exact @c763d11eae193e62f) (by decide)

theorem cb7d29a75af9aaad6 : Universal (edge ca24e8a8e80e59e26) 16 :=
  combine_pieces ca24e8a8e80e59e26 ceda454f7bf93fa49 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 4 (by exact @cf0886c772354fb69) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c5b6b0f3bda8cfc8e : Universal (edge c7ffc77318ea073a1) 21 :=
  combine_pieces c7ffc77318ea073a1 cc4135d9009cb13bf c8ca7b0b01774fcc2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c392f4e6c11198586) (by exact @cdb46ea3b6bbf91ce) (by decide) (by decide)

def ca47d8d4d37ec7ebf : Rule (edge c5dc342aac36b3a9b) :=
  labelled_rule c5dc342aac36b3a9b c2be4a491bcf37cda c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem cfb5200d907059f2e : Universal (edge c588d92c7af5a3dd5) 18 :=
  combine_pieces c588d92c7af5a3dd5 c0ae37ef04ff5dc83 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @c1a8d08634e829ba7) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cdd631efb0b7619b6 : Rule (edge c8ee3f1bb375504e4) :=
  labelled_rule c8ee3f1bb375504e4 c0b149af1820c471a c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem ca5832f60c5f62504 : Universal (edge c6ca88e1b27b49266) 16 :=
  LeafCertificates.relabel c6ca88e1b27b49266 c696da4b7337e89d2 ([0, 6, 7, 8, 9, 1, 2, 3, 4, 5, 10, 11, 12]).get false (by decide) (by decide) (by exact @c328ecb98a8233b29) (by decide)

theorem cd894aada219fd026 : Universal (edge c310c1cec33f3402e) 17 :=
  combine_pieces c310c1cec33f3402e c458979d1229cca63 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 4 (by exact @cef712aba9b3e1779) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c0692eb603dfb58ef : Rule (edge ca26888db24acff55) :=
  labelled_rule ca26888db24acff55 c4df6ac53fa6cc7c9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c3fda90ba299b9b96) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce10f4d94beacb8ff : Rule (edge ca26888db24acff55) :=
  labelled_rule ca26888db24acff55 cdc02e8a138f99634 c64498b3345987135 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @c3a79bdf59e72684d) (by decide) (by decide)

theorem c3ae512207cd3a930 : Universal (edge c226caa314ea60f05) 12 :=
  combine_pieces c226caa314ea60f05 ccdce5709991bdf62 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3]).get
    10 4 (by exact @c06936391081e7b9e) (by exact @c1b081e799af32f1d) (by decide) (by decide)

theorem cb43526dd2c1eda7a : Universal (edge c67dc992681901b70) 12 :=
  by_window ([cf7e2390106c4c8b2, cfa0cfbd8aa183ea4] : List (Rule (edge c67dc992681901b70))).get 12 0 5 (by decide) (by decide)

theorem c834784aad1c49973 : Universal (edge c8fea2854f0c89d1b) 9 :=
  LeafCertificates.relabel c8fea2854f0c89d1b cc865e2e7424f72ed ([4, 1, 2, 3, 0, 5, 6]).get false (by decide) (by decide) (by exact @c3ff1286aaa39eb67) (by decide)

theorem c221500050bf7eecc : Universal (edge c52ee7b57ae8eba8e) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c52ee7b57ae8eba8e))).get ([c264834d15acf9eed] : List (PortOrder.Rule (edge c52ee7b57ae8eba8e))).get 30 15 (by decide) (by decide) (by decide)

theorem c5a56d1ad0be00779 : Universal (edge c48164e1f77e01188) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c48164e1f77e01188))).get ([c0ad0dec528be6e6a] : List (PortOrder.Rule (edge c48164e1f77e01188))).get 32 16 (by decide) (by decide) (by decide)

theorem c389401deb2962334 : Universal (edge ca14ee3741abb9bbe) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca14ee3741abb9bbe))).get ([c876c2bd001eb7586] : List (PortOrder.Rule (edge ca14ee3741abb9bbe))).get 34 17 (by decide) (by decide) (by decide)

theorem c7c00443991a056d4 : Universal (edge c24903fd0a0ce3502) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c24903fd0a0ce3502))).get ([cdb126644f07432bb] : List (PortOrder.Rule (edge c24903fd0a0ce3502))).get 36 18 (by decide) (by decide) (by decide)

theorem c086ca9904f78b92d : Universal (edge c73dde39a52e1e48f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c73dde39a52e1e48f))).get ([c58d1ab6eb63f7549] : List (PortOrder.Rule (edge c73dde39a52e1e48f))).get 38 19 (by decide) (by decide) (by decide)

theorem cd52ba0c47b027cc4 : Universal (edge c831f205300645212) 22 :=
  combine_pieces c831f205300645212 c16a21055753ceb88 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @ccf785785e876dee8) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c000bda07b5b26f35 : Rule (edge cb8c8a06945caf478) :=
  labelled_rule cb8c8a06945caf478 c2173d6f991883e70 caded569391a9f18f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem caf17f6bd637e3e9f : Universal (edge c96e7ec3095fc3bda) 22 :=
  combine_pieces c96e7ec3095fc3bda c16a21055753ceb88 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @ccf785785e876dee8) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def ca42624bd876ccdf5 : Rule (edge c58222d5a480186a9) :=
  labelled_rule c58222d5a480186a9 c3e2bf66ed6b41059 caded569391a9f18f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @c750e190488a3619d) (by decide) (by decide)

def ccfb99d5f8c99c6bb : Rule (edge c9471b4461b66227a) :=
  labelled_rule c9471b4461b66227a cfbdb7fa1f183c64b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c5f229650bc697928) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd0e6738161ac55ae : Universal (edge c76f32e681ccac86a) 12 :=
  combine_pieces c76f32e681ccac86a c3782915105e7e428 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @cea7cef40601bcac0) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c4058d3da0ce35bb1 : Rule (edge c377f838d51693ee3) :=
  labelled_rule c377f838d51693ee3 c889979f29fc7dd9c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c9d77f0dc284c3d17) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7aafcd0beca79728 : Rule (edge c1c24468e30af2c44) :=
  labelled_rule c1c24468e30af2c44 c69d8d0d152c89ee5 caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @c750e190488a3619d) (by decide) (by decide)

def c6bff3400b7592814 : Rule (edge c7b8da36849eddc48) :=
  labelled_rule c7b8da36849eddc48 caa9b670edd814cb1 c5f2da4e15b509d7d ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    6 16 (by exact @c834a1ebfbea65086) (by exact @c826d99fbd1d1a0e7) (by decide) (by decide)

def c2fbba8d9fd562849 : Rule (edge c2416a0b978751b3b) :=
  labelled_rule c2416a0b978751b3b c014a5221047c15a2 caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @c750e190488a3619d) (by decide) (by decide)

def c2642fefb4abd9ef0 : Rule (edge c2416a0b978751b3b) :=
  labelled_rule c2416a0b978751b3b c8fc51f7eb37c7936 c16a21055753ceb88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @ccf785785e876dee8) (by decide) (by decide)

theorem c1646866cef575c3e : Universal (edge c1825d955a1fe6e46) 22 :=
  combine_pieces c1825d955a1fe6e46 c0c45fca790d3561d cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 12 (by exact @c93ef76c701161984) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

theorem cf779d974b654047f : Universal (edge c48eddc96d00f8c65) 17 :=
  combine_pieces c48eddc96d00f8c65 c0c45fca790d3561d cf6e31052a120d75e ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 2 (by exact @c93ef76c701161984) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c1c9ccaf111428e90 : Rule (edge c79d63f811de36f46) :=
  labelled_rule c79d63f811de36f46 c0ac2352b3caf5ecb c16a21055753ceb88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @ccf785785e876dee8) (by decide) (by decide)

def cb8bad23eb2ba846b : Rule (edge c79d63f811de36f46) :=
  labelled_rule c79d63f811de36f46 cc41115d31640a09c caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem c86ecaffdee541181 : Universal (edge c34c2a33fc0416140) 19 :=
  combine_pieces c34c2a33fc0416140 c8d09f03e8ac59138 cfbb457d060ee95f4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 7 (by exact @cca6c97a382befc21) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem c13b17e79e7b8cf47 : Universal (edge cbd2d7cc6b460a2c1) 12 :=
  combine_pieces cbd2d7cc6b460a2c1 c18811aacbb4254e5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @cbc2e149be66b2a55) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c049045d56dd0d6d6 : Rule (edge cb6fb09063bde7cb4) :=
  labelled_rule cb6fb09063bde7cb4 c6993d92638df356b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cbf55231a2fda49b4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb0f8b427d8892860 : Universal (edge c5597320d9cf307f7) 14 :=
  combine_pieces c5597320d9cf307f7 c7a6ae69638d2fc56 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @ccededbafcdb2d428) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ca9963e2de3c41a10 : Universal (edge ca95a3ef249d2cb6d) 16 :=
  combine_pieces ca95a3ef249d2cb6d c0a5632c1312041fb c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c6307ffe3b0a8a31e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c678cf2eb4ca2d72b : Rule (edge cc92e3d985dd32e99) :=
  labelled_rule cc92e3d985dd32e99 c6908af8c87dfe9b6 cb437ef57cee460c9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 15 (by exact @cad6b16d14ebaaee9) (by exact @c609b95e552e7cf4d) (by decide) (by decide)

theorem c6e50606763637406 : Universal (edge c7935c3608756c131) 18 :=
  combine_pieces c7935c3608756c131 c71bb0f31419789bf c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c0f0674cc39f1bfd9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc5e2350077605601 : Rule (edge caa81311501bf72ae) :=
  labelled_rule caa81311501bf72ae c6908af8c87dfe9b6 c82ad8bd9e11363d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 17 (by exact @cad6b16d14ebaaee9) (by exact @cfe7e20a02d803e6b) (by decide) (by decide)

def ca848f1b4af48430d : Rule (edge cd942126bf422492f) :=
  labelled_rule cd942126bf422492f c7f27ef9b1f26ba5f caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem c817e78e2a369dc63 : Universal (edge c24555648001a7f77) 22 :=
  combine_pieces c24555648001a7f77 ca2bb61f200a52868 cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 12 (by exact @c78fb8be97969d509) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

theorem c86e34997ef2cd2dd : Universal (edge cd4b3aa71a2e7d519) 17 :=
  combine_pieces cd4b3aa71a2e7d519 ca2bb61f200a52868 cfbb457d060ee95f4 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    17 7 (by exact @c78fb8be97969d509) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c36f18c7b2c8c014a : Rule (edge c853363fb582b2a90) :=
  labelled_rule c853363fb582b2a90 c950e2680d78b690a c582ae9482c476242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c36c912e33654c194) (by exact @ce3940088ab814865) (by decide) (by decide)

def c2096ff1d2c96fdb3 : Rule (edge c0c5b52a3b5e84642) :=
  labelled_rule c0c5b52a3b5e84642 c950e2680d78b690a caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem c138ac64c6ea97386 : Universal (edge c436920ecb9183eb7) 22 :=
  combine_pieces c436920ecb9183eb7 c16a21055753ceb88 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @ccf785785e876dee8) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cd90bd055eb056bcb : Rule (edge c4e0b0d43740c5078) :=
  labelled_rule c4e0b0d43740c5078 cd1287c7d2e9797b5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c3348779a20c5d4ed) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0f79685c07303f26 : Universal (edge c0cc7f81721b7fb5f) 20 :=
  combine_pieces c0cc7f81721b7fb5f cc4135d9009cb13bf cc90c45517e6d82d8 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 6, .inr 7, .inr 8, .inr 9, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c392f4e6c11198586) (by exact @c8bd1ec2905fee7db) (by decide) (by decide)

theorem cfa305101d512e811 : Universal (edge c0e0c299b4373a94e) 17 :=
  combine_pieces c0e0c299b4373a94e c363d3a53e90a7f1a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @c9ee43b87f46bed66) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c4e0f8ede79214852 : Rule (edge cb44680fab6c86b06) :=
  labelled_rule cb44680fab6c86b06 c2be4a491bcf37cda caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @c3c9adf61a4170915) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem cfb5a35aeecab7570 : Universal (edge c782342e55e69c9a5) 19 :=
  combine_pieces c782342e55e69c9a5 cb85db8d84d7b0900 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c4a2e864c91704943) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c179554eac174c059 : Rule (edge c2a6a3971531a23fd) :=
  labelled_rule c2a6a3971531a23fd c6908af8c87dfe9b6 c0ae37ef04ff5dc83 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 18 (by exact @cad6b16d14ebaaee9) (by exact @c1a8d08634e829ba7) (by decide) (by decide)

def cde987f9fb95f6fcd : Rule (edge c12c2c7b49010246c) :=
  labelled_rule c12c2c7b49010246c c0b149af1820c471a caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @c750e190488a3619d) (by decide) (by decide)

def ccc89fae8eedb1311 : Rule (edge c0f20fa7c37b9e40f) :=
  labelled_rule c0f20fa7c37b9e40f c70d5e1dc87ba4e89 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cc68e19d246a33a4a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0695dc1ddd571aaf : Rule (edge c655a535b44cceb3d) :=
  labelled_rule c655a535b44cceb3d c506505ea77394bb5 c473b01104bfae3f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c6a9f0cfe65ca0d98) (by decide) (by decide)

def cb369947a696694e8 : Rule (edge c0f20fa7c37b9e40f) :=
  labelled_rule c0f20fa7c37b9e40f cdc02e8a138f99634 caded569391a9f18f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 4, .inl 5, .inl 6]).get
    11 20 (by exact @ca56b91a581e8b1a1) (by exact @c750e190488a3619d) (by decide) (by decide)

theorem c40769176dd42c804 : Universal (edge c249617d152dc9935) 20 :=
  by_window ([c0f945ca8013a2fcb, cc670aa022722fdad] : List (Rule (edge c249617d152dc9935))).get 20 0 10 (by decide) (by decide)

theorem c5fac8a9f02f2500a : Universal (edge c343c464dbe68fd20) 16 :=
  combine_pieces c343c464dbe68fd20 c8aec74421afabc8f ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @cdb626d41bc0cdceb) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c532c9818f3454105 : Universal (edge c878e72e47dd4791a) 16 :=
  by_window ([c08976d6795f3b7c9, c3fcbe8e89cdfb855] : List (Rule (edge c878e72e47dd4791a))).get 16 0 8 (by decide) (by decide)

theorem cc622923fd76646a1 : Universal (edge c73cb432143519c55) 19 :=
  by_window ([cfb5ebf707d589c9d, c204f23598d666db1] : List (Rule (edge c73cb432143519c55))).get 19 0 8 (by decide) (by decide)

theorem c63ec609e3ac2d314 : Universal (edge c1d17bcc8cc3e589c) 16 :=
  by_window ([ca7e5ad23b1f0b519, cdf39e2f4efd1bb53] : List (Rule (edge c1d17bcc8cc3e589c))).get 16 0 8 (by decide) (by decide)

def c7aee5146cbd4df59 : Rule (edge c1a16266e588232f2) :=
  labelled_rule c1a16266e588232f2 cfc1afea475e16d81 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c3621537d5ebd28f3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb8557dce3ceab208 : Universal (edge c947016386ca36db4) 8 :=
  LeafCertificates.relabel c947016386ca36db4 c799c2a9c2039b151 ([1, 0, 2, 3, 4, 5]).get false (by decide) (by decide) (by exact @cb2d8d0798cef3c69) (by decide)

theorem cac14b3b5daa53418 : Universal (edge c6e0a46647fe32753) 12 :=
  LeafCertificates.relabel c6e0a46647fe32753 c6200cfaee516edbf ([6, 0, 7, 1, 2, 3, 4, 5]).get true (by decide) (by decide) (by exact @cbe6b6a5458f61eef) (by decide)

theorem cb4bfdf8d788e40dc : Universal (edge cf8a0205996894198) 12 :=
  LeafCertificates.relabel cf8a0205996894198 c4d5763c17e694970 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @c5d47bae03d533f18) (by decide)

theorem cc851d539bdb00003 : Universal (edge c3911dacfbbff29d5) 11 :=
  LeafCertificates.relabel c3911dacfbbff29d5 c6a2a73cc69847c07 ([1, 0, 2, 3, 4, 5, 6, 7]).get false (by decide) (by decide) (by exact @cd2ff7aa977527d65) (by decide)

noncomputable def c0bf8a2917c1b42b0 : PortOrder.Rule (edge cba8c5e65e247fc78) :=
  PortOrder.labelled cba8c5e65e247fc78 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 cd85ffc12312adc97 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 cd85ffc12312adc97 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c419f05139dd82b20) (by exact @c7227043c9b76d235))
    c288581935db1d1ff (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cba8c5e65e247fc78.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 cd85ffc12312adc97 c506505ea77394bb5) p)) (c288581935db1d1ff e.1) (c288581935db1d1ff e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

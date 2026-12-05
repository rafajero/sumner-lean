import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c6369105962725644 : Rule (edge c89a72cc6f1cdfcbc) :=
  labelled_rule c89a72cc6f1cdfcbc c333a878e83ea8d96 c6fba1069c4ec1dd6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

theorem c5dfa20511276b3a3 : Universal (edge cd30010ac453eb5ff) 13 :=
  LeafCertificates.relabel cd30010ac453eb5ff cc9918a81ea163407 ([1, 2, 3, 4, 9, 0, 10, 5, 6, 7, 8, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

def c420cd3b4afa691c6 : Rule (edge c7cea9db0cbf49de0) :=
  labelled_rule c7cea9db0cbf49de0 c333a878e83ea8d96 c8b00912fd05a124a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @ca61db4c829951a05) (by decide) (by decide)

def c4c38fe3822058c15 : Rule (edge ce8159cb040556ba7) :=
  labelled_rule ce8159cb040556ba7 c333a878e83ea8d96 c6a27f08c53af7109 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @cd87f35df5413c4ea) (by decide) (by decide)

def cb00eaff5568f1a5d : Rule (edge ca8d86b780cd73e3d) :=
  labelled_rule ca8d86b780cd73e3d c333a878e83ea8d96 c69acc07597788da3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c8c2a47424511baef) (by decide) (by decide)

theorem c6d32b1fbc2ceed17 : Universal (edge c2d130bf4ea88cfed) 15 :=
  by_window ([c1f9a4b51ef2d176f, c78b573a2d392bae4] : List (Rule (edge c2d130bf4ea88cfed))).get 15 0 7 (by decide) (by decide)

theorem cbd66e2ca7563c10d : Universal (edge cd502d623f7cbe1a1) 18 :=
  combine_pieces cd502d623f7cbe1a1 ca282e1e1c9e3dbd2 c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5]).get
    9 12 (by exact @cc5ecbedd8b054a9b) (by exact @c6bce324a84cd929f) (by decide) (by decide)

def cd7d3c0f0163c8bfc : Rule (edge cbcb28e16ea13111a) :=
  labelled_rule cbcb28e16ea13111a c978b27b426afd45d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @ce49c49061286595e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c587dd584800048ae : Rule (edge cbcb28e16ea13111a) :=
  labelled_rule cbcb28e16ea13111a c4038fb9b25c265fd c6fba1069c4ec1dd6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

def c82b20c10861a48a0 : Rule (edge c34041b5c87bba4f3) :=
  labelled_rule c34041b5c87bba4f3 c4038fb9b25c265fd c8b00912fd05a124a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @ca61db4c829951a05) (by decide) (by decide)

theorem c32c1e9309a7173a3 : Universal (edge c166d49ded61963ea) 19 :=
  combine_pieces c166d49ded61963ea c7ee418bb889beef0 c27f5d0888828a199 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @cb03968306f208b9c) (by exact @c6bce324a84cd929f) (by decide) (by decide)

def cabd3098a7d7e44f7 : Rule (edge c60ecea8afd8ae37e) :=
  labelled_rule c60ecea8afd8ae37e c6b07fa49339657a6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cd620ff36d2931dbc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2c07d23dcfcb4654 : Rule (edge c60ecea8afd8ae37e) :=
  labelled_rule c60ecea8afd8ae37e c23c160a343dda29e c6fba1069c4ec1dd6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

def cea355f126e49d9dc : Rule (edge c9609221f639ccdb3) :=
  labelled_rule c9609221f639ccdb3 c23c160a343dda29e c8b00912fd05a124a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @ca61db4c829951a05) (by decide) (by decide)

theorem cbf048e329767f28e : Universal (edge cf69b0f820ea9885f) 19 :=
  by_window ([c1cdd55ec4d799731, cd85cf095898e1209] : List (Rule (edge cf69b0f820ea9885f))).get 19 3 7 (by decide) (by decide)

def ca5be497d62ee5c5d : Rule (edge c23007f2e61b168c1) :=
  labelled_rule c23007f2e61b168c1 c23c160a343dda29e c6553416062e0a63b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c0856f526a5d2d6b5) (by decide) (by decide)

theorem c6883bc0093af4503 : Universal (edge c0394d8fc2e2a98c5) 11 :=
  LeafCertificates.relabel c0394d8fc2e2a98c5 cfdf9afd738369538 ([1, 2, 3, 4, 7, 8, 9, 0, 5, 6]).get false (by decide) (by decide) (by exact @c4a75a99446309ffa) (by decide)

def caa8082d0dda9cf9d : Rule (edge cbcc88beb61de3bf5) :=
  labelled_rule cbcc88beb61de3bf5 c7a22703560b97a4c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cfd704ad9676ef86a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cad9015a0f666816b : Rule (edge cbcc88beb61de3bf5) :=
  labelled_rule cbcc88beb61de3bf5 c23c160a343dda29e c69acc07597788da3 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c8c2a47424511baef) (by decide) (by decide)

def c98734804e3edf3db : Rule (edge caf87662ee7cf6ddd) :=
  labelled_rule caf87662ee7cf6ddd c439aa6bdc946a6d7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c578b8d49b420e9bf) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cfdf740bf8e8472e4 : PortOrder.Rule (edge cf365597b7fee12d8) :=
  PortOrder.labelled cf365597b7fee12d8 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 3 16 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf365597b7fee12d8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c2199ed0868d6a7a5 : PortOrder.Rule (edge cf365597b7fee12d8) :=
  PortOrder.labelled cf365597b7fee12d8 (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 12 0) (PortOrder.four 16 2 14 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c6bce324a84cd929f) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf365597b7fee12d8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c27f5d0888828a199 c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s13r0t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 6 true 0 0) 30 :=
  SingleCatalog.placed _ c9bf4c81222ac0f5a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ccb25e0c693205eb4) (by decide)

theorem s14r0t0 : Universal (PendantPivot.Growth (edge c9bf4c81222ac0f5a) 10 true 0 0) 30 :=
  SingleCatalog.placed _ c9bf4c81222ac0f5a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ccb25e0c693205eb4) (by decide)

theorem cf43a8d6ad4b465a5 : Universal (edge c1c3430e0d6e6d3a9) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1c3430e0d6e6d3a9))).get ([c3db2e18f4a22d8fa] : List (PortOrder.Rule (edge c1c3430e0d6e6d3a9))).get 22 11 (by decide) (by decide) (by decide)

def c7f034453a5110bdf : Rule (edge cffafb39b6cd3dcfb) :=
  labelled_rule cffafb39b6cd3dcfb c5eae2b08ab6c43da c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @c6e5944b8e7c40df7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c16013300395b7a07 : Rule (edge c9af1b1b8bc3b5236) :=
  labelled_rule c9af1b1b8bc3b5236 c62611521a2e03098 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c6c1660ded6b9a9bf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c06ac7ad12c46753d : Universal (edge c6f64ef4df0020586) 12 :=
  LeafCertificates.relabel c6f64ef4df0020586 c27f5d0888828a199 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem c77512837ab54ca75 : Universal (edge c1d6fc0437b8224df) 12 :=
  LeafCertificates.relabel c1d6fc0437b8224df c78d47a8e9917fd50 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

noncomputable def c7e3cf196b4815262 : PortOrder.Rule (edge cd40e58c98864cb87) :=
  PortOrder.labelled cd40e58c98864cb87 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c875f1e58602ed998 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c875f1e58602ed998 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd845e86cda0eaea9) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd40e58c98864cb87.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c875f1e58602ed998 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7593f3fa148db3e4 : PortOrder.Rule (edge c1a282c2b92837fa7) :=
  PortOrder.labelled c1a282c2b92837fa7 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd6d05cbfb9e94ac4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd6d05cbfb9e94ac4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb98698b572a81ff6) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1a282c2b92837fa7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd6d05cbfb9e94ac4 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cdc8f03440a2b61a9 : PortOrder.Rule (edge cf78e1bfd80b6b74f) :=
  PortOrder.labelled cf78e1bfd80b6b74f (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c12e082247e662f4b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c12e082247e662f4b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6711c352c8efe93d) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf78e1bfd80b6b74f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c12e082247e662f4b c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4139b28f7e06427d : PortOrder.Rule (edge c78017daa0b9d4c96) :=
  PortOrder.labelled c78017daa0b9d4c96 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4b10e91dadccae49 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4b10e91dadccae49 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cc079161383afedbe) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78017daa0b9d4c96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4b10e91dadccae49 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c0659eced263881d7 : Universal (edge c7f13429e1eb0beed) 17 :=
  combine_pieces c7f13429e1eb0beed cc41115d31640a09c c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c531d89ddfd732936) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

noncomputable def cd1969f7d70e4ad58 : PortOrder.Rule (edge cc3ca20434379fa64) :=
  PortOrder.labelled cc3ca20434379fa64 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4ad0abe317c70f7b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c4ad0abe317c70f7b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb749a47362d6dd38) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc3ca20434379fa64.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c4ad0abe317c70f7b c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3aef14ee1661b3e6 : PortOrder.Rule (edge c30417d2bc3578ae5) :=
  PortOrder.labelled c30417d2bc3578ae5 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3e6487ef4db59851 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c3e6487ef4db59851 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf5ead38d9358485f) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30417d2bc3578ae5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c3e6487ef4db59851 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6b5727aa0fe1e4a3 : PortOrder.Rule (edge c3afa68dbc25c128a) :=
  PortOrder.labelled c3afa68dbc25c128a (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8932e7373d7e02fc c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c8932e7373d7e02fc c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c1b4b7de897a987d4) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3afa68dbc25c128a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c8932e7373d7e02fc c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf08a9d872ee2ef71 : PortOrder.Rule (edge ca54ce5a1966141bc) :=
  PortOrder.labelled ca54ce5a1966141bc (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc9f46d9c48448070 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc9f46d9c48448070 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0c45c1b467b1b87e) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca54ce5a1966141bc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc9f46d9c48448070 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c4bdcbb3e96c80ee9 : PortOrder.Rule (edge cd009f5cd230d9bf1) :=
  PortOrder.labelled cd009f5cd230d9bf1 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ceeed238d9d1b0881 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ceeed238d9d1b0881 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c8ea35e0a7df8af21) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd009f5cd230d9bf1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ceeed238d9d1b0881 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1a63544cff9fad5f : PortOrder.Rule (edge ceec4223cbbf17487) :=
  PortOrder.labelled ceec4223cbbf17487 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cceedb13ec03da896 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cceedb13ec03da896 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c63d8278837271dfa) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ceec4223cbbf17487.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cceedb13ec03da896 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6f785c69c3f3c85d : PortOrder.Rule (edge c77f8d099961a63e4) :=
  PortOrder.labelled c77f8d099961a63e4 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c40f69b94a6c6a7ae c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c40f69b94a6c6a7ae c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cbc8504fcaa836f39) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c77f8d099961a63e4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c40f69b94a6c6a7ae c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c86e35d0fbb1aa6e4 : PortOrder.Rule (edge c78c42d77b2016d81) :=
  PortOrder.labelled c78c42d77b2016d81 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2427908969e8320f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2427908969e8320f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c8b08b115381bc6c0) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78c42d77b2016d81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2427908969e8320f c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cc8ffc81ea8940efd : Rule (edge cadcae52664f8a659) :=
  labelled_rule cadcae52664f8a659 c506505ea77394bb5 c6e2caeb0514de694 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cda6262c3ac0b9a77) (by decide) (by decide)

theorem cd6d36908daae9849 : Universal (edge cf3c188ce8aa449b1) 12 :=
  LeafCertificates.relabel cf3c188ce8aa449b1 c5b2427cc007e3941 ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c57797312344633e1 : Universal (edge c3cdd7aa7a7b9d512) 13 :=
  LeafCertificates.relabel c3cdd7aa7a7b9d512 caa4a918809db4dc3 ([12, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem cac46ff77e77aa87b : Universal (edge c925c61d7e8519347) 12 :=
  LeafCertificates.relabel c925c61d7e8519347 ce53dbd5099375142 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

noncomputable def cc8e1ed8203ba0548 : PortOrder.Rule (edge cadb00f671d61aa32) :=
  PortOrder.labelled cadb00f671d61aa32 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc80884b839208b56 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc80884b839208b56 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd20593a2f49febab) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cadb00f671d61aa32.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc80884b839208b56 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c96eb61a59f204919 : PortOrder.Rule (edge c0765165e4b16ef1d) :=
  PortOrder.labelled c0765165e4b16ef1d (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c67996fa3f11938e2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c67996fa3f11938e2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cd3dd95aa256ca23e) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0765165e4b16ef1d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c67996fa3f11938e2 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd37336c18190dcc3 : PortOrder.Rule (edge cc9a5027ac077d291) :=
  PortOrder.labelled cc9a5027ac077d291 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c85b7e23e6b1ee20c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c85b7e23e6b1ee20c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c494aab20d17c5f9e) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc9a5027ac077d291.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c85b7e23e6b1ee20c c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c446f6d7a2bb458a7 : PortOrder.Rule (edge c0f4e73c5ad79ae27) :=
  PortOrder.labelled c0f4e73c5ad79ae27 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c44b6896ff7a97ea0 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c44b6896ff7a97ea0 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @caec16810081ec79d) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0f4e73c5ad79ae27.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c44b6896ff7a97ea0 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca8e7b7478b6fe2c2 : PortOrder.Rule (edge c39ba9cb734630c30) :=
  PortOrder.labelled c39ba9cb734630c30 (PortOrder.four 0 3 12 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ccc1eb71d24391c82 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ccc1eb71d24391c82 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c089949a5063fd581) (by exact @c7227043c9b76d235))
    c9f26a415c83d037c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c39ba9cb734630c30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ccc1eb71d24391c82 c506505ea77394bb5) p)) (c9f26a415c83d037c e.1) (c9f26a415c83d037c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c7d2d70e1c35e7db4 : PortOrder.Rule (edge c15e951b39d51184b) :=
  PortOrder.labelled c15e951b39d51184b (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60810a297eaa9d92 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c60810a297eaa9d92 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf9be8ef999b106d5) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c15e951b39d51184b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c60810a297eaa9d92 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ceb20f595d5b9adee : PortOrder.Rule (edge c78bdbf1e81a6e530) :=
  PortOrder.labelled c78bdbf1e81a6e530 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9998848295fa9af8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c9998848295fa9af8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c0865dcfedc9ab2e4) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c78bdbf1e81a6e530.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c9998848295fa9af8 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c99f11d312d4d25d0 : PortOrder.Rule (edge c283ca23b3d22ba35) :=
  PortOrder.labelled c283ca23b3d22ba35 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc49a469a2f371ed5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc49a469a2f371ed5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cbd66d3d5a88c299d) (by exact @c7227043c9b76d235))
    c58eb5faa4ed2cb5a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c283ca23b3d22ba35.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc49a469a2f371ed5 c506505ea77394bb5) p)) (c58eb5faa4ed2cb5a e.1) (c58eb5faa4ed2cb5a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c2cf385cefd03d514 : Universal (edge c61f7667dd20d950e) 12 :=
  LeafCertificates.relabel c61f7667dd20d950e c5b2427cc007e3941 ([0, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem cf821be96869fb676 : Universal (edge ce8b04d2761e731f7) 13 :=
  LeafCertificates.relabel ce8b04d2761e731f7 caa4a918809db4dc3 ([12, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem c52bac01ca2205015 : Universal (edge c1570293770b20007) 12 :=
  LeafCertificates.relabel c1570293770b20007 c78d47a8e9917fd50 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c9d03c915279aafac : Universal (edge c6bea9586df354b61) 12 :=
  LeafCertificates.relabel c6bea9586df354b61 ce53dbd5099375142 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem c431ae68aff4ed10f : Universal (edge cd247ff861f93628a) 13 :=
  LeafCertificates.relabel cd247ff861f93628a cc80884b839208b56 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11]).get false (by decide) (by decide) (by exact @cd20593a2f49febab) (by decide)

theorem c61a1857083a87c29 : Universal (edge c19e16d14ec7a1304) 14 :=
  LeafCertificates.relabel c19e16d14ec7a1304 c67996fa3f11938e2 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cd3dd95aa256ca23e) (by decide)

theorem c28ba776248c2e7f8 : Universal (edge ca98baeb3e9c05df7) 15 :=
  LeafCertificates.relabel ca98baeb3e9c05df7 c85b7e23e6b1ee20c ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c494aab20d17c5f9e) (by decide)

theorem c9596192c29381d23 : Universal (edge cd9b28ea72dd2c2d5) 16 :=
  LeafCertificates.relabel cd9b28ea72dd2c2d5 c44b6896ff7a97ea0 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @caec16810081ec79d) (by decide)

theorem ce73ecae1f50d9be3 : Universal (edge c8d835640c284842a) 17 :=
  combine_pieces c8d835640c284842a cc41115d31640a09c ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c531d89ddfd732936) (by exact @c95041e7cf40f304b) (by decide) (by decide)

theorem c4f23467bc4ae6117 : Universal (edge c4b776eeeca65a302) 13 :=
  LeafCertificates.relabel c4b776eeeca65a302 ccc1eb71d24391c82 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11]).get false (by decide) (by decide) (by exact @c089949a5063fd581) (by decide)

theorem c05207a3ac445dc13 : Universal (edge c291955c65a44cf2e) 14 :=
  LeafCertificates.relabel c291955c65a44cf2e c60810a297eaa9d92 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cf9be8ef999b106d5) (by decide)

theorem c7ea8adb76de55a81 : Universal (edge cb54beeb3a5dafc85) 15 :=
  LeafCertificates.relabel cb54beeb3a5dafc85 c9998848295fa9af8 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c0865dcfedc9ab2e4) (by decide)

noncomputable def cac5dd6ba0224c4e3 : PortOrder.Rule (edge c424245a2a9daafef) :=
  PortOrder.labelled c424245a2a9daafef (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5328d561eb473d86 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5328d561eb473d86 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c959c07bdb7751dc9) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c424245a2a9daafef.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5328d561eb473d86 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c32b22754a90eda86 : Universal (edge c32b7146e12cd6520) 14 :=
  LeafCertificates.relabel c32b7146e12cd6520 cc49a469a2f371ed5 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @cbd66d3d5a88c299d) (by decide)

noncomputable def c55a31a3f0a9ca96e : PortOrder.Rule (edge c79752645f0b8ba09) :=
  PortOrder.labelled c79752645f0b8ba09 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c13431cfcb89f9d74 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c13431cfcb89f9d74 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c3d9dd5d49e08c3fc) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79752645f0b8ba09.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c13431cfcb89f9d74 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c30ec504dcf216538 : PortOrder.Rule (edge ca0b285e781984d6a) :=
  PortOrder.labelled ca0b285e781984d6a (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5824973d0664d3d8 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c5824973d0664d3d8 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c53d5390b4b5de280) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca0b285e781984d6a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c5824973d0664d3d8 c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c41894e1dc85050ad : Universal (edge c869bb6d8523f977c) 15 :=
  LeafCertificates.relabel c869bb6d8523f977c cbb51183791921b3c ([2, 5, 11, 12, 13, 9, 0, 10, 1, 3, 4, 6, 7, 8]).get true (by decide) (by decide) (by exact @c621dab49bddb5cfe) (by decide)

theorem cc7717df21c53c032 : Universal (edge c3384ef1ce9de602e) 12 :=
  LeafCertificates.relabel c3384ef1ce9de602e c78d47a8e9917fd50 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c4b195888819b8386 : Universal (edge c9f1879454bdb92f5) 13 :=
  ScoreSeed.by_scores ([c78bd445e4451d162, c1e58ca0f5af6aa45] : List (Rule (edge c9f1879454bdb92f5))).get 13 5 6 (by decide) c07d9a24f75368cd2

theorem c6299454c4dab6c59 : Universal (edge ce570cb3b20bf621e) 12 :=
  LeafCertificates.relabel ce570cb3b20bf621e c5b2427cc007e3941 ([0, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9]).get false (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem c6289899f4df2e802 : Universal (edge c8c3858f3eae2fa92) 13 :=
  LeafCertificates.relabel c8c3858f3eae2fa92 caa4a918809db4dc3 ([0, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9, 12]).get false (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

theorem ccc08e3615f07357b : Universal (edge c7949b5e5ae8c8f67) 12 :=
  LeafCertificates.relabel c7949b5e5ae8c8f67 c27f5d0888828a199 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get false (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem c11faf13cc8c136e6 : Universal (edge cd660af138769066e) 13 :=
  LeafCertificates.relabel cd660af138769066e cb05ad0c67a07c176 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11]).get false (by decide) (by decide) (by exact @ce7cb31f3a37bc9d1) (by decide)

theorem cf3a64d7cbfab9c08 : Universal (edge c7e8d4065d28622f1) 14 :=
  LeafCertificates.relabel c7e8d4065d28622f1 c343530a9fa0d6937 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @c690dce94fdcf599e) (by decide)

theorem c9a1a6a86d0f600f7 : Universal (edge c6a04acb8344a1cd2) 15 :=
  LeafCertificates.relabel c6a04acb8344a1cd2 c2cafa5c2707eb2bb ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @ce2468cc58c322171) (by decide)

theorem c615fae2470dc7a1c : Universal (edge c9383bf949156906d) 16 :=
  LeafCertificates.relabel c9383bf949156906d c5d50a88e93b6b2cd ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c7d7dc2af7230a590) (by decide)

theorem c951754a85ecd0112 : Universal (edge cdc8bd14edc7a64bd) 17 :=
  combine_pieces cdc8bd14edc7a64bd cc41115d31640a09c c9196becda0bf7b74 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 8 (by exact @c531d89ddfd732936) (by exact @c1c1ff65b5013cb1a) (by decide) (by decide)

theorem ca39e378dc655eacf : Universal (edge ce45d34dee9a8e1e3) 13 :=
  LeafCertificates.relabel ce45d34dee9a8e1e3 cc9918a81ea163407 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

theorem c0c1ec5917be0b45b : Universal (edge ca3d5d39dc2062bec) 14 :=
  LeafCertificates.relabel ca3d5d39dc2062bec c31e4c9a5122f5eeb ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12]).get false (by decide) (by decide) (by exact @ce2c3791a3666591a) (by decide)

theorem cf8eba7d4df350c97 : Universal (edge cfdc218791fefa0e7) 15 :=
  LeafCertificates.relabel cfdc218791fefa0e7 c99764c077985db3a ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8, 11, 12, 13]).get false (by decide) (by decide) (by exact @c08ceb1db493ed678) (by decide)

noncomputable def cb9c759c128ed9b0b : PortOrder.Rule (edge ce045631c4abebce6) :=
  PortOrder.labelled ce045631c4abebce6 (PortOrder.four 0 3 15 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c72ef18244b40c45a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c72ef18244b40c45a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cae2241eb437b4492) (by exact @c7227043c9b76d235))
    c1008e0c259864200 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce045631c4abebce6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c72ef18244b40c45a c506505ea77394bb5) p)) (c1008e0c259864200 e.1) (c1008e0c259864200 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6dfd1faab0f96cf9 : PortOrder.Rule (edge c618793e9c21acc54) :=
  PortOrder.labelled c618793e9c21acc54 (PortOrder.four 0 3 14 0) (PortOrder.four 0 3 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd357806a88ebc508 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cd357806a88ebc508 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cacf84c17cdf945f4) (by exact @c7227043c9b76d235))
    c113e1dbe98a90204 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c618793e9c21acc54.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cd357806a88ebc508 c506505ea77394bb5) p)) (c113e1dbe98a90204 e.1) (c113e1dbe98a90204 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca31f54ecd36a256c : Universal (edge cd6549060a0192647) 12 :=
  by_window ([cc4024e6fdf11522d, c56bc1f145b5b7c24] : List (Rule (edge cd6549060a0192647))).get 12 0 6 (by decide) (by decide)

theorem cbfc4a2e3182dccb2 : Universal (edge c74e7cc0adea4e92c) 12 :=
  LeafCertificates.relabel c74e7cc0adea4e92c cff45595defe678a4 ([0, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5]).get true (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem c0fec4c9f09c8a4a1 : Universal (edge cc8d9684e4694c8e6) 13 :=
  LeafCertificates.relabel cc8d9684e4694c8e6 ca2d3676af074cf83 ([12, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5, 0]).get true (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem c46b9da885b877965 : Universal (edge c83106206266703c2) 12 :=
  LeafCertificates.relabel c83106206266703c2 ce53dbd5099375142 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10]).get true (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem c0f4c800f4b48aa6d : Universal (edge cadd78277c315770a) 13 :=
  LeafCertificates.relabel cadd78277c315770a cc80884b839208b56 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @cd20593a2f49febab) (by decide)

theorem c09ee4d533082214e : Universal (edge ce25cbce3c0f1f0b8) 18 :=
  by_window ([c702a7ec55343948e, c0c497f9530e93a4d] : List (Rule (edge ce25cbce3c0f1f0b8))).get 18 6 0 (by decide) (by decide)

def cb79f36f1a70c619f : Rule (edge c12bc9d2d51907628) :=
  labelled_rule c12bc9d2d51907628 c6eaf8a0284fe5abe c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @cae88638fed8cc7a2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb82b55404868980e : Rule (edge cbd17f4744f72641a) :=
  labelled_rule cbd17f4744f72641a c37c00a8e60092f28 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @c2a0ca6e33100d007) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb9595ec9cdce13ad : Universal (edge c78491d759f146f2c) 13 :=
  LeafCertificates.relabel c78491d759f146f2c ccc1eb71d24391c82 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @c089949a5063fd581) (by decide)

theorem ca8580c49788c3709 : Universal (edge c595ecadb6481bcd7) 14 :=
  LeafCertificates.relabel c595ecadb6481bcd7 c60810a297eaa9d92 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cf9be8ef999b106d5) (by decide)

theorem ce276c4fcff498aa7 : Universal (edge ca88a29abe0508fa5) 15 :=
  LeafCertificates.relabel ca88a29abe0508fa5 c9998848295fa9af8 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c0865dcfedc9ab2e4) (by decide)

theorem c3b65dd09d5522425 : Universal (edge c7c52d9766cfaffc3) 14 :=
  LeafCertificates.relabel c7c52d9766cfaffc3 cc49a469a2f371ed5 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @cbd66d3d5a88c299d) (by decide)

theorem s22r0t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 2 true 0 0) 30 :=
  SingleCatalog.placed _ c3bc113bda2ecbdfb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c12c771970aa614be) (by decide)

def c8902c6c5eb00490e : Rule (edge c7f00e845b8c86435) :=
  labelled_rule c7f00e845b8c86435 c12e16300403f7d51 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @cf3482d901cfe5a4a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c019f5e5cbfe7bc7f : Rule (edge cf2b1a7609b0f7e08) :=
  labelled_rule cf2b1a7609b0f7e08 c83714ccc6559b3bf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @cb50c4771d90060a7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfd2d59468f74d01f : Universal (edge c73ffd74a8d219558) 13 :=
  LeafCertificates.relabel c73ffd74a8d219558 cc9918a81ea163407 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11]).get false (by decide) (by decide) (by exact @c1108e7ff2f849037) (by decide)

theorem c285a67b90b07d7c6 : Universal (edge c18cccbb1c7c974d5) 14 :=
  LeafCertificates.relabel c18cccbb1c7c974d5 c31e4c9a5122f5eeb ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12]).get false (by decide) (by decide) (by exact @ce2c3791a3666591a) (by decide)

theorem c0f55572ee7c14c4a : Universal (edge ca3157e3e9e27ac83) 15 :=
  LeafCertificates.relabel ca3157e3e9e27ac83 c99764c077985db3a ([1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c08ceb1db493ed678) (by decide)

theorem s23r0t0 : Universal (PendantPivot.Growth (edge c3bc113bda2ecbdfb) 6 true 0 0) 30 :=
  SingleCatalog.placed _ c3bc113bda2ecbdfb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c12c771970aa614be) (by decide)

theorem c43757c9e20e9178e : Universal (edge cbd3f94cc220e7a6c) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbd3f94cc220e7a6c))).get ([c515331bed3270fc4] : List (PortOrder.Rule (edge cbd3f94cc220e7a6c))).get 22 11 (by decide) (by decide) (by decide)

theorem ce610258e1f1d19a3 : Universal (edge c2281ddfbab88c889) 12 :=
  LeafCertificates.relabel c2281ddfbab88c889 c5eae2b08ab6c43da ([0, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9]).get false (by decide) (by decide) (by exact @c6e5944b8e7c40df7) (by decide)

theorem ca10fb327315e9f66 : Universal (edge c5d70246f2051cc44) 13 :=
  LeafCertificates.relabel c5d70246f2051cc44 c62611521a2e03098 ([0, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9, 12]).get false (by decide) (by decide) (by exact @c6c1660ded6b9a9bf) (by decide)

theorem cdeac5c09e6948c58 : Universal (edge c32892c2d1373de66) 12 :=
  LeafCertificates.relabel c32892c2d1373de66 c27f5d0888828a199 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get true (by decide) (by decide) (by exact @c6bce324a84cd929f) (by decide)

theorem cb01b91e78fa7557b : Universal (edge c09b8f4b189ded1d6) 12 :=
  LeafCertificates.relabel c09b8f4b189ded1d6 c78d47a8e9917fd50 ([6, 1, 2, 3, 4, 9, 0, 10, 5, 7, 8]).get true (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem cf845473abad93bc0 : Universal (edge c68775a8bd619ba6b) 13 :=
  LeafCertificates.relabel c68775a8bd619ba6b c875f1e58602ed998 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11]).get false (by decide) (by decide) (by exact @cd845e86cda0eaea9) (by decide)

theorem c37b8e105cb53a79b : Universal (edge c9560b2a16d4ddeab) 14 :=
  LeafCertificates.relabel c9560b2a16d4ddeab cd6d05cbfb9e94ac4 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cb98698b572a81ff6) (by decide)

theorem cd5b79bc82ab8c06b : Universal (edge c4030b14291463b1b) 15 :=
  LeafCertificates.relabel c4030b14291463b1b c12e082247e662f4b ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c6711c352c8efe93d) (by decide)

theorem c01216405f3046d8c : Universal (edge ca638fdfc5e9d95db) 16 :=
  LeafCertificates.relabel ca638fdfc5e9d95db c4b10e91dadccae49 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cc079161383afedbe) (by decide)

theorem ce47918fb0ac9d6c3 : Universal (edge c4af96c37bef60851) 13 :=
  LeafCertificates.relabel c4af96c37bef60851 c4ad0abe317c70f7b ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11]).get false (by decide) (by decide) (by exact @cb749a47362d6dd38) (by decide)

theorem ce0930556ad8ed362 : Universal (edge c35694973a8111ebc) 14 :=
  LeafCertificates.relabel c35694973a8111ebc c3e6487ef4db59851 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cf5ead38d9358485f) (by decide)

theorem c7477c9cd6d985c12 : Universal (edge c7cbd17c599d928be) 15 :=
  LeafCertificates.relabel c7cbd17c599d928be c8932e7373d7e02fc ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c1b4b7de897a987d4) (by decide)

theorem c6f7d365ab9287edd : Universal (edge ca89203c30a6529d9) 16 :=
  LeafCertificates.relabel ca89203c30a6529d9 cc9f46d9c48448070 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c0c45c1b467b1b87e) (by decide)

theorem c0e4127c534df87fc : Universal (edge c356aa62900772bb5) 14 :=
  LeafCertificates.relabel c356aa62900772bb5 ceeed238d9d1b0881 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @c8ea35e0a7df8af21) (by decide)

theorem c4386bb2f5febee95 : Universal (edge c53d14b4d2fa07253) 15 :=
  LeafCertificates.relabel c53d14b4d2fa07253 cceedb13ec03da896 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c63d8278837271dfa) (by decide)

theorem ce2e96a17f1c6f6c0 : Universal (edge c7346b84665d97a77) 16 :=
  LeafCertificates.relabel c7346b84665d97a77 c40f69b94a6c6a7ae ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cbc8504fcaa836f39) (by decide)

theorem ce86d7a1fa4e00503 : Universal (edge c1a8d35b7bbe5b5df) 15 :=
  LeafCertificates.relabel c1a8d35b7bbe5b5df c2427908969e8320f ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c8b08b115381bc6c0) (by decide)

theorem c2877cc28b07ebea3 : Universal (edge c88dd149036209be0) 11 :=
  by_window ([c44b01d63b2aa9f33, c780a6450879caac4] : List (Rule (edge c88dd149036209be0))).get 11 0 5 (by decide) (by decide)

theorem cf25351b36c8ef763 : Universal (edge cbd5483809732cccc) 12 :=
  LeafCertificates.relabel cbd5483809732cccc ce53dbd5099375142 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4]).get false (by decide) (by decide) (by exact @c5441ab5031a13c12) (by decide)

theorem c353e36e588307cca : Universal (edge cc994fa5882001852) 12 :=
  LeafCertificates.relabel cc994fa5882001852 cff45595defe678a4 ([0, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5]).get false (by decide) (by decide) (by exact @cd4d07b2ecf49f0d8) (by decide)

theorem cb97101fbe3d28022 : Universal (edge c19d1145edf23de13) 13 :=
  LeafCertificates.relabel c19d1145edf23de13 ca2d3676af074cf83 ([0, 3, 6, 7, 8, 9, 10, 1, 11, 2, 4, 5, 12]).get false (by decide) (by decide) (by exact @c7a859c050ff8c2b6) (by decide)

theorem ca0fa1dd4496b867f : Universal (edge c3babf8e4f1e88f1b) 12 :=
  LeafCertificates.relabel c3babf8e4f1e88f1b c78d47a8e9917fd50 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4]).get false (by decide) (by decide) (by exact @caed3f8a6bd319c76) (by decide)

theorem c2b9815858e85ec4e : Universal (edge c008ee44528e9566e) 13 :=
  LeafCertificates.relabel c008ee44528e9566e cf56545ed6ee87023 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11]).get false (by decide) (by decide) (by exact @cfa4b2bf83dd9b1f0) (by decide)

theorem c3af11e9c2de1d079 : Universal (edge ca40d20e4d06585cf) 14 :=
  LeafCertificates.relabel ca40d20e4d06585cf c506bd7a6b0ced382 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @c06d93ce66a1f9c2c) (by decide)

theorem cd4d13f731bcb5e5a : Universal (edge c3cdc10a812b18cad) 15 :=
  LeafCertificates.relabel c3cdc10a812b18cad c139d03ee0b4bca02 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c799235c1e2af230a) (by decide)

theorem ce7453cd8245589f1 : Universal (edge c4623e68d73cd9552) 16 :=
  LeafCertificates.relabel c4623e68d73cd9552 cbfb9dc90a76091e0 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c6b85abaf7c865ac2) (by decide)

theorem cd00b0f2cf73e1e49 : Universal (edge c363d214acb4d709e) 13 :=
  LeafCertificates.relabel c363d214acb4d709e c3fbf778d0786516b ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11]).get false (by decide) (by decide) (by exact @ccdb0585be39a4033) (by decide)

theorem ca04a1b4c7c8547c1 : Universal (edge cb0895899cf43ebe1) 14 :=
  LeafCertificates.relabel cb0895899cf43ebe1 c7e8b5f5cbbb3148d ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cc2f186eb0857f0dc) (by decide)

theorem cd4048fdc4a422d83 : Universal (edge c809fb9f576a003f8) 15 :=
  LeafCertificates.relabel c809fb9f576a003f8 cf2b4fe7c17995d1b ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @cb54159f35f6695aa) (by decide)

theorem c5cbb3330df755f22 : Universal (edge ce13abba3996c1513) 16 :=
  LeafCertificates.relabel ce13abba3996c1513 c00e124c23d3aefd5 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c05fe8e95d4cba7b2) (by decide)

theorem cedab4e143d7b3ddf : Universal (edge c08bd2bd4a3b5b070) 14 :=
  LeafCertificates.relabel c08bd2bd4a3b5b070 c66bc1ddcd9559a2e ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12]).get false (by decide) (by decide) (by exact @cb58abc78f39d7ae5) (by decide)

theorem cce76e930ccdece61 : Universal (edge ce76ae6e6a147ef8b) 15 :=
  LeafCertificates.relabel ce76ae6e6a147ef8b c0e21b24fc48c7e65 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13]).get false (by decide) (by decide) (by exact @c26db5f3ed9c1dfc7) (by decide)

theorem c7d3737e095344dec : Universal (edge c52527bd3dad0d02f) 8 :=
  LeafCertificates.relabel c52527bd3dad0d02f c02f0697c085855b0 ([1, 0, 4, 5, 6, 7, 2, 3]).get true (by decide) (by decide) (by exact @cd5ec8708f7a2c3dc) (by decide)

theorem c330cbdaab38270cd : Universal (edge c2afb0eb77bb789de) 12 :=
  LeafCertificates.relabel c2afb0eb77bb789de c5b2427cc007e3941 ([0, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9]).get true (by decide) (by decide) (by exact @cf1277f59bdf38bbf) (by decide)

theorem cf42d9a3acdd20aba : Universal (edge cfe566341ba80080e) 13 :=
  LeafCertificates.relabel cfe566341ba80080e caa4a918809db4dc3 ([12, 7, 2, 3, 4, 5, 10, 1, 11, 6, 8, 9, 0]).get true (by decide) (by decide) (by exact @cdcea6d2eac607086) (by decide)

def cb2dff399d6ba310e : Rule (edge cca416bd213ba979a) :=
  labelled_rule cca416bd213ba979a c499c02101933df31 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @cb2126c31513eb970) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc89cd6daf1fdfcae : Universal (edge c11eb112e3dbca5cf) 10 :=
  by_window ([cb5ab2719e3283399, c5082aeffc653da72] : List (Rule (edge c11eb112e3dbca5cf))).get 10 0 5 (by decide) (by decide)

def c7985ddf5c105c104 : Rule (edge c3ba6c7ed883c8228) :=
  labelled_rule c3ba6c7ed883c8228 ca65f3752dd371085 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cf0f8a7d38b2c7c8c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c63c9832acf3813f3 : Universal (edge ccf730f251a41056c) 10 :=
  combine_pieces ccf730f251a41056c ccb075213b30108c0 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6]).get
    10 2 (by exact @c2a7201ed03bed864) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca477c2324231ac28 : Rule (edge c94a32a1f616cabde) :=
  labelled_rule c94a32a1f616cabde c333a878e83ea8d96 ccb075213b30108c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c2a7201ed03bed864) (by decide) (by decide)

def c1401bab78559ce1e : Rule (edge cc03f0b320da8b8fe) :=
  labelled_rule cc03f0b320da8b8fe cd32b3c611eef6386 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c29c3c9168ce5f8f2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c59478bcb69b31612 : Rule (edge c5f81bba22ab4a871) :=
  labelled_rule c5f81bba22ab4a871 c67f448123e00458b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c50c3aa606132e2cf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1552bb6a5518e647 : Rule (edge c1f452eea28d06712) :=
  labelled_rule c1f452eea28d06712 c333a878e83ea8d96 c1cf5b1ec8ad8fc58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c60530594dc3b2608) (by decide) (by decide)

def c35008061e9c0c1cf : Rule (edge c152534c1ae17280f) :=
  labelled_rule c152534c1ae17280f c5f037a3c0115d4a3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cec46ce5b80923865) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c42345de388437d55 : Universal (edge cba24dfebe20b1c3e) 16 :=
  combine_pieces cba24dfebe20b1c3e caa9b670edd814cb1 c8421b4c4b5211b41 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inr 10]).get
    6 12 (by exact @c834a1ebfbea65086) (by exact @c0bd319d588d8c0bf) (by decide) (by decide)

def c59f5c2b2ec7b8c52 : Rule (edge c7791b74b14434f96) :=
  labelled_rule c7791b74b14434f96 c56badc2c619df6ed c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @cecb7285ce531ad4d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc6eaf8bb01ee164c : Rule (edge c8f5adcb3d66f1fd7) :=
  labelled_rule c8f5adcb3d66f1fd7 c8421b4c4b5211b41 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @c0bd319d588d8c0bf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cea7956c6b3d020bf : Universal (edge ccd8d232bded64644) 17 :=
  combine_pieces ccd8d232bded64644 ca282e1e1c9e3dbd2 cbb368a05b5d4b5d4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 4, .inl 5]).get
    9 11 (by exact @cc5ecbedd8b054a9b) (by exact @cc32429031f2986bd) (by decide) (by decide)

theorem c3ff1286aaa39eb67 : Universal (edge cc865e2e7424f72ed) 9 :=
  by_window ([c7e901383d8f119f3, c91e37b6129897c2f] : List (Rule (edge cc865e2e7424f72ed))).get 9 4 0 (by decide) (by decide)

theorem c0a10b82c6015a7db : Universal (edge ca7e3d063d2a13046) 14 :=
  by_window ([cb16575a5a08143fb, cda348568441ec8e1] : List (Rule (edge ca7e3d063d2a13046))).get 14 4 0 (by decide) (by decide)

theorem c6b60042b498e2efb : Universal (edge cef89b38643d5f28f) 19 :=
  PortOrder.by_crossing ([] : List (Rule (edge cef89b38643d5f28f))).get ([c038ec3d1960d7192, cbdf8ee1822bcd04c] : List (PortOrder.Rule (edge cef89b38643d5f28f))).get 19 9 (by decide) (by decide) (by decide)

def c33d25edb56345041 : Rule (edge c8c5882f412d794ae) :=
  labelled_rule c8c5882f412d794ae c9f4474a78448ce41 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c457d98b90c8f0cf3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7ff674e8549abbb0 : Rule (edge c083a6ef82af866bf) :=
  labelled_rule c083a6ef82af866bf c49f00de4144d8146 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @caa883ebab13c234b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c72c699b0fee9b44d : Universal (edge c2db4f97835cacbce) 17 :=
  combine_pieces c2db4f97835cacbce caa9b670edd814cb1 ce0a424399cb7fcf7 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 1, .inl 2, .inl 3, .inr 10, .inr 11]).get
    6 13 (by exact @c834a1ebfbea65086) (by exact @c468b103e3612d748) (by decide) (by decide)

theorem c7ff90fa14c529825 : Universal (edge c80d121e35a26bff1) 16 :=
  combine_pieces c80d121e35a26bff1 caa9b670edd814cb1 cb5e7a8cc37fe2eb0 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inr 9, .inr 10]).get
    6 12 (by exact @c834a1ebfbea65086) (by exact @c226284660dbb9cbb) (by decide) (by decide)

theorem c12d44f60b7a0e3c4 : Universal (edge c786ab7c3988270d9) 15 :=
  combine_pieces c786ab7c3988270d9 caa9b670edd814cb1 ccb89d19304ba995e ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inr 8, .inr 9]).get
    6 11 (by exact @c834a1ebfbea65086) (by exact @c8720d4d46412de0c) (by decide) (by decide)

def c86d2ebca0548ec64 : Rule (edge cc48aa8d368a5d3a6) :=
  labelled_rule cc48aa8d368a5d3a6 ccb89d19304ba995e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c8720d4d46412de0c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c85b01451df7cc340 : Universal (edge c5edbdb8126376f66) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5edbdb8126376f66))).get ([cefa9df9a490040c1] : List (PortOrder.Rule (edge c5edbdb8126376f66))).get 24 12 (by decide) (by decide) (by decide)

def c14991d4ccc4af91a : Rule (edge cada350c8dbb1b0d3) :=
  labelled_rule cada350c8dbb1b0d3 cdde628a3d5e4b51d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cefb6dd662d4818c9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cebed92d53e54b8c6 : Universal (edge ca3d9a3acef6d5321) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca3d9a3acef6d5321))).get ([c772060622939dbdc] : List (PortOrder.Rule (edge ca3d9a3acef6d5321))).get 28 14 (by decide) (by decide) (by decide)

theorem c9a21b646323ec94b : Universal (edge c84c551679c009659) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c84c551679c009659))).get ([caf64a4f8b1ddc27e] : List (PortOrder.Rule (edge c84c551679c009659))).get 30 15 (by decide) (by decide) (by decide)

theorem cfc85cf64e3716d72 : Universal (edge c29bfc6d15aa80245) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c29bfc6d15aa80245))).get ([c18085712c5a5c87d] : List (PortOrder.Rule (edge c29bfc6d15aa80245))).get 32 16 (by decide) (by decide) (by decide)

theorem c87ba832cf1de2142 : Universal (edge c9c8551ce28e8edf1) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9c8551ce28e8edf1))).get ([c2732671f1e5aa4cd] : List (PortOrder.Rule (edge c9c8551ce28e8edf1))).get 34 17 (by decide) (by decide) (by decide)

theorem c62acc41bdb900be3 : Universal (edge c87be5774dd47fd74) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c87be5774dd47fd74))).get ([c43560f87f8073f9c] : List (PortOrder.Rule (edge c87be5774dd47fd74))).get 36 18 (by decide) (by decide) (by decide)

theorem c5a27dca959afaf21 : Universal (edge c8019f1c1a946d47c) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8019f1c1a946d47c))).get ([c2be6b6a65ca98b35] : List (PortOrder.Rule (edge c8019f1c1a946d47c))).get 38 19 (by decide) (by decide) (by decide)

def c3d8d409633dad8b4 : Rule (edge ce743d932832b32d2) :=
  labelled_rule ce743d932832b32d2 c0d1a526667ea5184 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    19 0 (by exact @cbeecaa381bdfb732) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0a62c43fa419ad65 : Rule (edge c56e1aabd65aaae8a) :=
  labelled_rule c56e1aabd65aaae8a c362eeaac93c37d90 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @c7955985e1eb150a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c71765dfbe07e47d8 : Universal (edge c67b4b9c3e68a4fdc) 20 :=
  combine_pieces c67b4b9c3e68a4fdc cd44f966a45cc99ab cf28ef7a57fd837fe ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @ceb311bbe4db571c9) (by exact @c50ecabe941d954c0) (by decide) (by decide)

def c82ad71ae969de373 : Rule (edge c23901697193a724b) :=
  labelled_rule c23901697193a724b c506505ea77394bb5 ce32e6dbac28f452d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ccc10e9401d2ab78c) (by decide) (by decide)

theorem ced3c662d49a424ee : Universal (edge ce77aeefb9ab54344) 8 :=
  LeafCertificates.relabel ce77aeefb9ab54344 c3165e793cc359389 ([1, 0, 3, 4, 5, 6, 2]).get false (by decide) (by decide) (by exact @c60b695e6a2a53ae8) (by decide)

theorem c728067bb6466549c : Universal (edge c35b62040b618451f) 12 :=
  LeafCertificates.relabel c35b62040b618451f c5fe7407cc4bd797a ([4, 5, 6, 7, 1, 0, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @ca3335373f6aa1caf) (by decide)

theorem c215ccac60e79b58f : Universal (edge c67db83ab12d4dda0) 13 :=
  LeafCertificates.relabel c67db83ab12d4dda0 c4e3428bba522ac19 ([1, 2, 3, 4, 7, 8, 9, 10, 0, 5, 6]).get true (by decide) (by decide) (by exact @c3bd25ea0f722963d) (by decide)

theorem c25a943fa6c8b0db9 : Universal (edge c9509deaf599ca7f8) 12 :=
  LeafCertificates.relabel c9509deaf599ca7f8 c4058fe9fa3f5eeef ([1, 0, 2, 3, 6, 7, 8, 9, 4, 5]).get false (by decide) (by decide) (by exact @cdfbcc4dc5bc7838d) (by decide)

def c5538d2e2b90a10b0 : Rule (edge c767533bf655ec19e) :=
  labelled_rule c767533bf655ec19e cb1458b339d227420 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @cff838b54336b5853) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfb899334b60b2eaa : Universal (edge c339d8496bcfa9d55) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c339d8496bcfa9d55))).get ([ca101f0310558f0f8] : List (PortOrder.Rule (edge c339d8496bcfa9d55))).get 22 11 (by decide) (by decide) (by decide)

def c0e4fa2c83c3cb26e : Rule (edge cf2af0047e197f9e1) :=
  labelled_rule cf2af0047e197f9e1 c94723d537edb3839 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @ce672ba19412392b0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1e17081b942fce76 : Rule (edge cf2af0047e197f9e1) :=
  labelled_rule cf2af0047e197f9e1 c506505ea77394bb5 cf46702854835fbc6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c210b7f60b1baaa8f) (by decide) (by decide)

def c9d3b3094458d34bb : Rule (edge c67341e5c09c303db) :=
  labelled_rule c67341e5c09c303db c01653013c086ebb6 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cd7334cbefec76e49) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cdea82650f5afa57a : PortOrder.Rule (edge ca27722adf5c73275) :=
  PortOrder.labelled ca27722adf5c73275 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca27722adf5c73275.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c08e3da87564837ec c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd84d949b6152955 : PortOrder.Rule (edge cfb89cb43dfd30dad) :=
  PortOrder.labelled cfb89cb43dfd30dad (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cfb89cb43dfd30dad.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c08e3da87564837ec c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8a54ec6e1bf9bd89 : PortOrder.Rule (edge cf248acf7dec1443b) :=
  PortOrder.labelled cf248acf7dec1443b (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf248acf7dec1443b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c08e3da87564837ec c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5a9f5d6e3411de8c : PortOrder.Rule (edge c0e152eb4881c65e1) :=
  PortOrder.labelled c0e152eb4881c65e1 (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0e152eb4881c65e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c08e3da87564837ec c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0f059da6600c80b6 : PortOrder.Rule (edge cf0e2b1895dce59e5) :=
  PortOrder.labelled cf0e2b1895dce59e5 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf0e2b1895dce59e5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c08e3da87564837ec c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb12cbf1e9b8e4593 : PortOrder.Rule (edge cb8a25e66a83ae74d) :=
  PortOrder.labelled cb8a25e66a83ae74d (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb8a25e66a83ae74d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c08e3da87564837ec c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cc8388795e1b4d84f : PortOrder.Rule (edge c2d1b0208823301b3) :=
  PortOrder.labelled c2d1b0208823301b3 (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2d1b0208823301b3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c08e3da87564837ec c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c443d8fea375b9698 : PortOrder.Rule (edge cf54ec7a8428eb334) :=
  PortOrder.labelled cf54ec7a8428eb334 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 13 0) (PortOrder.four 0 20 13 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c08e3da87564837ec c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c08e3da87564837ec c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c739895c025db614e) (by exact @c7227043c9b76d235))
    cdb913ef58fc2bb1b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf54ec7a8428eb334.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c08e3da87564837ec c506505ea77394bb5) p)) (cdb913ef58fc2bb1b e.1) (cdb913ef58fc2bb1b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cecc4e319c7c30ec2 : Universal (edge ca956919c07c026e3) 13 :=
  LeafCertificates.relabel ca956919c07c026e3 c08e3da87564837ec ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c739895c025db614e) (by decide)

def c334bc994054c11a1 : Rule (edge c231eb590c84a362b) :=
  labelled_rule c231eb590c84a362b c506505ea77394bb5 c3b57f6b57ee72e5d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7e6db01441c0a85e) (by decide) (by decide)

def cab52789948352617 : Rule (edge c231eb590c84a362b) :=
  labelled_rule c231eb590c84a362b c7f58aa1e52b89dfd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @c55efdb2563a68f54) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc80954b4c6b1871e : Universal (edge c4db9de1c1568aed5) 19 :=
  combine_pieces c4db9de1c1568aed5 cd44f966a45cc99ab c9e2cf1bb5278f819 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @ceb311bbe4db571c9) (by exact @c679b91b0c93e5fb4) (by decide) (by decide)

theorem cb192a34b6bfb6bb2 : Universal (edge c5c6a01b68ef7f63f) 16 :=
  by_window ([ccf8fbc70cdd9fda7, ca5046ed15023c9ce] : List (Rule (edge c5c6a01b68ef7f63f))).get 16 8 0 (by decide) (by decide)

theorem cd645a05291f71174 : Universal (edge cb2efff7ad78bd079) 20 :=
  combine_pieces cb2efff7ad78bd079 cd44f966a45cc99ab c12c14c9a5018381c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @ceb311bbe4db571c9) (by exact @c4ad3226a56a898c1) (by decide) (by decide)

theorem c5846932ee2e8e41c : Universal (edge c3378912abcd0c9eb) 13 :=
  LeafCertificates.relabel c3378912abcd0c9eb c7117a70d9d2704e7 ([0, 4, 5, 6, 7, 1, 2, 3, 8, 9, 10]).get true (by decide) (by decide) (by exact @cb45e006870120d03) (by decide)

def c4ebd9cde4703c0f2 : Rule (edge c1af6b6894d859906) :=
  labelled_rule c1af6b6894d859906 c506505ea77394bb5 c10878cb4510280e4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cfdb066925aec5370) (by decide) (by decide)

def c10a197bebfa06db6 : Rule (edge c6f1bb928ec8a7835) :=
  labelled_rule c6f1bb928ec8a7835 c506505ea77394bb5 cce36e44c26a07973 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c32a0e54e132f7035) (by decide) (by decide)

noncomputable def cbe5ae30503b3e922 : PortOrder.Rule (edge cc57efa02fdb0d43f) :=
  PortOrder.labelled cc57efa02fdb0d43f (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests c506505ea77394bb5 c84fb1505e4d04528 c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c84fb1505e4d04528 c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c860c5f6fd020492f) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c3b03a072b45592b5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc57efa02fdb0d43f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c84fb1505e4d04528 c333a878e83ea8d96 c506505ea77394bb5) p)) (c3b03a072b45592b5 e.1) (c3b03a072b45592b5 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3b805c14293a51dd : Universal (edge cdf14b4165043bd9d) 16 :=
  by_window ([cf6ccf503819b3a1a, c3c95e4bab7df3ed0] : List (Rule (edge cdf14b4165043bd9d))).get 16 8 0 (by decide) (by decide)

theorem cc0975b02d4ea292a : Universal (edge c4535f67359c712d3) 13 :=
  LeafCertificates.relabel c4535f67359c712d3 c05676e477ead01d5 ([1, 2, 3, 4, 7, 8, 9, 10, 0, 5, 6]).get true (by decide) (by decide) (by exact @c81b3a7955cdf5424) (by decide)

def c937f934d76a58747 : Rule (edge c86536681be136e83) :=
  labelled_rule c86536681be136e83 c26d46c90d56aa6a7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c84434fb3b4808ec5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4de9d471bab77f2f : Universal (edge cc5676bbe70c05cb8) 14 :=
  combine_pieces cc5676bbe70c05cb8 c3adb420ef0525533 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @c600e828d8f7722b9) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem ccf5d0236a83f1637 : Universal (edge c0fe28246241df624) 15 :=
  by_window ([ca838f3d283c7b9ca] : List (Rule (edge c0fe28246241df624))).get 15 2 6 (by decide) (by decide)

def c34a343c6d3cbc9c2 : Rule (edge c6a59c175ceb04d72) :=
  labelled_rule c6a59c175ceb04d72 c506505ea77394bb5 c7624864e1dc4a0ec ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c664fd46921e08a79) (by decide) (by decide)

def c60ab85b21cf24c0d : Rule (edge c6a59c175ceb04d72) :=
  labelled_rule c6a59c175ceb04d72 c5558f43bd6e26bd7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @cf733e81921d71fd7) (by exact @c23283b870e88006f) (by decide) (by decide)

def c0fce5cf57e151f3b : Rule (edge c6a59c175ceb04d72) :=
  labelled_rule c6a59c175ceb04d72 c544777eb603f49ca c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cf4c3ab59767c35f6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c01525eab60d4321f : Rule (edge c13151334f98b1fe8) :=
  labelled_rule c13151334f98b1fe8 ce0d6f4434fd4c1a2 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @cf9128c349402e635) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c71eb4ea9c1dce07d : Rule (edge cdcc89cca5731722e) :=
  labelled_rule cdcc89cca5731722e c506505ea77394bb5 c553e5488aa6ba941 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c3ac5645e0ff8fd31) (by decide) (by decide)

def cd2cbc6d2ca8efd9f : Rule (edge cdcc89cca5731722e) :=
  labelled_rule cdcc89cca5731722e c5558f43bd6e26bd7 c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 3)]).get
    10 4 (by exact @cf733e81921d71fd7) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c517410b66c3d6413 : Rule (edge cdcc89cca5731722e) :=
  labelled_rule cdcc89cca5731722e c9968f591c875e5e5 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @c902996fc30a40908) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb6b60c8511cc3830 : Rule (edge cfbcde392ea6227e4) :=
  labelled_rule cfbcde392ea6227e4 cee5cdd75a79d5953 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c00fcb6c5654e6848) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c786ead8c52574a78 : Universal (edge cf482401a42406b39) 14 :=
  combine_pieces cf482401a42406b39 c9e88790e199f7d0e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @c03119ac3325117dd) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c11b5826010ceabb2 : Universal (edge c563b7edbeec68fe2) 15 :=
  by_window ([cbb58da8e3c1e2dd9] : List (Rule (edge c563b7edbeec68fe2))).get 15 3 5 (by decide) (by decide)

theorem c55e69f81ffa8cadb : Universal (edge c38395abd072b8384) 13 :=
  LeafCertificates.relabel c38395abd072b8384 cee5cdd75a79d5953 ([2, 1, 0, 8, 9, 5, 6, 7, 3, 4, 10]).get true (by decide) (by decide) (by exact @c00fcb6c5654e6848) (by decide)

def cd4a338ceed6fe333 : Rule (edge c35741875202b3598) :=
  labelled_rule c35741875202b3598 c506505ea77394bb5 c88dde89fb244511c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c524262581ee105db) (by decide) (by decide)

def cbe6b8d56da68f41c : Rule (edge c35741875202b3598) :=
  labelled_rule c35741875202b3598 c2a10e47bc930b2e7 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c48a4a12e6e60104e : PortOrder.Rule (edge ce668605b8624bedd) :=
  PortOrder.labelled ce668605b8624bedd (PortOrder.four 0 3 8 0) (PortOrder.four 0 3 11 0) (PortOrder.four 0 11 11 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2d09ca67da35b9b7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2d09ca67da35b9b7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c89b372940d817b90) (by exact @c7227043c9b76d235))
    c97965d1aaff86237 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce668605b8624bedd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2d09ca67da35b9b7 c506505ea77394bb5) p)) (c97965d1aaff86237 e.1) (c97965d1aaff86237 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c0c79f55e26bdf377 : Rule (edge cb66478ac95ca7196) :=
  labelled_rule cb66478ac95ca7196 c8b278aa75a2d9c56 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @cb2db92fe920e7bfd) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c23b3781ee1b4cd40 : PortOrder.Rule (edge cb837fb432a14bcc3) :=
  PortOrder.labelled cb837fb432a14bcc3 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb837fb432a14bcc3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8f12c4bccb69ca56 : PortOrder.Rule (edge c4cb8f9cd28ed5788) :=
  PortOrder.labelled c4cb8f9cd28ed5788 (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4cb8f9cd28ed5788.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cee7d2c120788b7b8 : PortOrder.Rule (edge cf81291807480fed2) :=
  PortOrder.labelled cf81291807480fed2 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf81291807480fed2.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c62eeafa48336d83d : PortOrder.Rule (edge cde3666eaa5470aad) :=
  PortOrder.labelled cde3666eaa5470aad (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cde3666eaa5470aad.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5d5ace0de9b2ae55 : PortOrder.Rule (edge cf38973347c0dcee9) :=
  PortOrder.labelled cf38973347c0dcee9 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf38973347c0dcee9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c2a10e47bc930b2e7 c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c67e551e5ce60d8e2 : PortOrder.Rule (edge c0a85c85874555288) :=
  PortOrder.labelled c0a85c85874555288 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0a85c85874555288.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c2a10e47bc930b2e7 c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cea461f869fa2214b : PortOrder.Rule (edge cc0d8a1ac9799b0dc) :=
  PortOrder.labelled cc0d8a1ac9799b0dc (PortOrder.four 0 8 11 0) (PortOrder.four 0 8 13 0) (PortOrder.four 0 19 13 0)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c15ec0f81c8425af2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc0d8a1ac9799b0dc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c15ec0f81c8425af2 e.1) (c15ec0f81c8425af2 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c02f910f8def13c1d : PortOrder.Rule (edge ced6d5771dba5c9ca) :=
  PortOrder.labelled ced6d5771dba5c9ca (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    c9081f9b2557364a7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ced6d5771dba5c9ca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cae77c5f32ce736ce c506505ea77394bb5) p)) (c9081f9b2557364a7 e.1) (c9081f9b2557364a7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c49a145a54dca8531 : PortOrder.Rule (edge ced6d5771dba5c9ca) :=
  PortOrder.labelled ced6d5771dba5c9ca (PortOrder.four 3 0 11 0) (PortOrder.four 3 0 13 0) (PortOrder.four 14 0 13 0)
    (PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c506505ea77394bb5 c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c8a8cf4ec072c7f9e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ced6d5771dba5c9ca.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c506505ea77394bb5 c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c8a8cf4ec072c7f9e e.1) (c8a8cf4ec072c7f9e e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c48012cef4e063863 : Rule (edge ce958035e5d86f5ac) :=
  labelled_rule ce958035e5d86f5ac ca5d142cc9f8f54b0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c964ddcd50d4fe906) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c475b80a16c7bcd55 : Universal (edge cc58de0914ed93311) 18 :=
  combine_pieces cc58de0914ed93311 c4a0df04e3fd216fe ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9]).get
    16 8 (by exact @c6eed5316de261b82) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def cb2f84870d1a51c5a : Rule (edge c332d6b7fb97ef923) :=
  labelled_rule c332d6b7fb97ef923 c506505ea77394bb5 c13ee27c2bc0118da ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ccd567f2a55feba9d) (by decide) (by decide)

def c89e86496be25bf5d : Rule (edge c332d6b7fb97ef923) :=
  labelled_rule c332d6b7fb97ef923 cf8a8477beb57096b c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c7dbc01764f1ef405) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd60cfb390d61a134 : Universal (edge c05810d4c6cb6aab5) 12 :=
  LeafCertificates.relabel c05810d4c6cb6aab5 c9e2cf1bb5278f819 ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9]).get true (by decide) (by decide) (by exact @c679b91b0c93e5fb4) (by decide)

theorem c6e373fb07e610a11 : Universal (edge ce57c9a5faa334fd4) 15 :=
  by_window ([c7a861044aa15e342, cb535850c178e0892] : List (Rule (edge ce57c9a5faa334fd4))).get 15 5 0 (by decide) (by decide)

theorem ce3e26ed3298e914c : Universal (edge ca297e5dfde1788c2) 20 :=
  combine_pieces ca297e5dfde1788c2 c69d8d0d152c89ee5 c2a10e47bc930b2e7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @cbccbd63f07f4506b) (by decide) (by decide)

def c66ae471705e819b8 : Rule (edge c702b98f5daaf9a02) :=
  labelled_rule c702b98f5daaf9a02 c4781a4657d72e7b6 c07e17431856fc10d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @c83d23b3564eb8f29) (by decide) (by decide)

theorem c108913f75612c483 : Universal (edge c0da54b95d34ef793) 21 :=
  combine_pieces c0da54b95d34ef793 c014a5221047c15a2 c2a10e47bc930b2e7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @cbccbd63f07f4506b) (by decide) (by decide)

def c00e209deefd48eb1 : Rule (edge ca37c15cde96c4db8) :=
  labelled_rule ca37c15cde96c4db8 c41bbac28903fe5e9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @ce688c8c45bb76103) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c09ba6fd074c84408 : PortOrder.Rule (edge c94f67ea80fdb0922) :=
  PortOrder.labelled c94f67ea80fdb0922 (PortOrder.four 3 1 11 0) (PortOrder.four 3 1 13 0) (PortOrder.four 15 1 14 0)
    (PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c4781a4657d72e7b6 c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cd06fbaed28e3fe49) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    ca18c85913e07fdf5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c94f67ea80fdb0922.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c4781a4657d72e7b6 c2a10e47bc930b2e7 c506505ea77394bb5) p)) (ca18c85913e07fdf5 e.1) (ca18c85913e07fdf5 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c057eebbf7394e85d : Universal (edge c634c32c6ec97a93e) 19 :=
  combine_pieces c634c32c6ec97a93e c24fcced8f2a8fb0e cccbd120e27151e1b ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    11 12 (by exact @c0b033d90cc63bfc9) (by exact @ce5b78253f6eaa3f2) (by decide) (by decide)

theorem c64bf49156feba7f8 : Universal (edge c5ce5dc951087cc8d) 14 :=
  by_window ([cb7eb6a0e0399f196, c5aa1a3b8195d1f77] : List (Rule (edge c5ce5dc951087cc8d))).get 14 4 0 (by decide) (by decide)

def c6a3c21fb9f2620d0 : Rule (edge c614cfc68f3872366) :=
  labelled_rule c614cfc68f3872366 c4038fb9b25c265fd c66361c02a11ce899 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @ccd90f5e99c03a3a5) (by decide) (by decide)

theorem cda2c51d3fb1e96d5 : Universal (edge c5ca3a1169b97a03a) 13 :=
  LeafCertificates.relabel c5ca3a1169b97a03a c05676e477ead01d5 ([7, 8, 9, 10, 1, 2, 3, 4, 0, 5, 6]).get false (by decide) (by decide) (by exact @c81b3a7955cdf5424) (by decide)

theorem c892db76323003e3a : Universal (edge c30a5418987438abe) 11 :=
  LeafCertificates.relabel c30a5418987438abe ced9016732b54980d ([7, 1, 2, 3, 4, 8, 0, 5, 6]).get false (by decide) (by decide) (by exact @c6b3d5ae4b80dd313) (by decide)

def c49481197ab4b38b0 : Rule (edge cc6c244d77baa9118) :=
  labelled_rule cc6c244d77baa9118 c78968f3564ae1427 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c099b04b1babfdc06) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c540e648c22be9a13 : Rule (edge c90386858da001593) :=
  labelled_rule c90386858da001593 c23c160a343dda29e c66361c02a11ce899 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @ccd90f5e99c03a3a5) (by decide) (by decide)

theorem c54f162d5393215dc : Universal (edge c4baa4b68083c1465) 21 :=
  combine_pieces c4baa4b68083c1465 c7f27ef9b1f26ba5f c2a10e47bc930b2e7 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c5386fa7250073d7f) (by exact @cbccbd63f07f4506b) (by decide) (by decide)

def c337509a9217cae70 : Rule (edge c5bf2cb847ba62f6b) :=
  labelled_rule c5bf2cb847ba62f6b c610b7f39ce6e06a1 c66361c02a11ce899 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @ccd90f5e99c03a3a5) (by decide) (by decide)

theorem c7f21c9eab3d1a327 : Universal (edge cf2c3a647995678a4) 11 :=
  combine_pieces cf2c3a647995678a4 c93b14bb413803bef c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inl 5, .inl 6]).get
    11 1 (by exact @ca8cc91cba6c44042) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c17ad29102526a568 : Rule (edge c2d5f937cb7a68968) :=
  labelled_rule c2d5f937cb7a68968 c24d4cc08c467aca8 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c6406fe855dd45906) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc5d13a54e7d7cc87 : Rule (edge c2d5f937cb7a68968) :=
  labelled_rule c2d5f937cb7a68968 c333a878e83ea8d96 cca1f508967164f7c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c1222e231a23732e4) (by decide) (by decide)

noncomputable def cc52a1189cc76d59c : PortOrder.Rule (edge c7c74bd998d86c53a) :=
  PortOrder.labelled c7c74bd998d86c53a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 14 16 13 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7c74bd998d86c53a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca110e4171dd1a029 : PortOrder.Rule (edge c7c74bd998d86c53a) :=
  PortOrder.labelled c7c74bd998d86c53a (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 16 2 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    c78a2dd749f9f0189 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7c74bd998d86c53a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) p)) (c78a2dd749f9f0189 e.1) (c78a2dd749f9f0189 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c5051e7140692016f : Rule (edge c49afa4eabbd4a0bf) :=
  labelled_rule c49afa4eabbd4a0bf c4038fb9b25c265fd cca1f508967164f7c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c1222e231a23732e4) (by decide) (by decide)

theorem ce73b509c098b9d31 : Universal (edge cabf5f69803cdc681) 16 :=
  by_window ([c8fe865a8799e8efa, cb6f799f33fc48c3f] : List (Rule (edge cabf5f69803cdc681))).get 16 4 0 (by decide) (by decide)

def cfd865025669bcb5e : Rule (edge ce638a1573bdc3dd0) :=
  labelled_rule ce638a1573bdc3dd0 c57d76fca34cb4529 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c6b6d6c7d525e8a84) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c7dfc9650ea9ed40f : PortOrder.Rule (edge c36c0380b3d4fd9d5) :=
  PortOrder.labelled c36c0380b3d4fd9d5 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 15 17 13 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36c0380b3d4fd9d5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca4d258e4be2980b7 : PortOrder.Rule (edge c36c0380b3d4fd9d5) :=
  PortOrder.labelled c36c0380b3d4fd9d5 (PortOrder.four 4 2 11 0) (PortOrder.four 4 2 13 0) (PortOrder.four 17 2 15 0)
    (PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @cdc2b1b079392c4a9) (by exact @cbccbd63f07f4506b) (by exact @c7227043c9b76d235))
    cd32dc2d6952a758a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c36c0380b3d4fd9d5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c318e866e782d32cc c2a10e47bc930b2e7 c506505ea77394bb5) p)) (cd32dc2d6952a758a e.1) (cd32dc2d6952a758a e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c97686a5bec7a7376 : Rule (edge c8d0f2ac01a05a232) :=
  labelled_rule c8d0f2ac01a05a232 cae77c5f32ce736ce c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    13 0 (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb8bf39584486ed15 : Rule (edge cdb917deb69229598) :=
  labelled_rule cdb917deb69229598 c4f1ba70635e6fc89 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c46c778720743f6d7) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c30869221ba9a0e0e : PortOrder.Rule (edge c80f49eafcc8b29b1) :=
  PortOrder.labelled c80f49eafcc8b29b1 (PortOrder.four 0 2 11 0) (PortOrder.four 0 2 13 0) (PortOrder.four 0 13 13 0)
    (PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cdc2b1b079392c4a9) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    cd077e4d7e1ce6aae (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c80f49eafcc8b29b1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) p)) (cd077e4d7e1ce6aae e.1) (cd077e4d7e1ce6aae e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c998133e3e8335de6 : PortOrder.Rule (edge ce36b3b0556071bbb) :=
  PortOrder.labelled ce36b3b0556071bbb (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce36b3b0556071bbb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cae77c5f32ce736ce c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ce270d6a11be0395f : PortOrder.Rule (edge c13d46e5f946c4bdb) :=
  PortOrder.labelled c13d46e5f946c4bdb (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c13d46e5f946c4bdb.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e cae77c5f32ce736ce c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c1b7923a5e148c994 : PortOrder.Rule (edge c68e967159f1c535c) :=
  PortOrder.labelled c68e967159f1c535c (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 17 13 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    ca44513dffc498db0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c68e967159f1c535c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 cae77c5f32ce736ce c506505ea77394bb5) p)) (ca44513dffc498db0 e.1) (ca44513dffc498db0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cbef4285777822fcd : PortOrder.Rule (edge c41efd8cf1c7f4509) :=
  PortOrder.labelled c41efd8cf1c7f4509 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cae77c5f32ce736ce c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    cf4b8d8c786a80622 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c41efd8cf1c7f4509.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cae77c5f32ce736ce c506505ea77394bb5) p)) (cf4b8d8c786a80622 e.1) (cf4b8d8c786a80622 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c3de334e93044d2fb : Rule (edge c6ced594553ecb3d9) :=
  labelled_rule c6ced594553ecb3d9 c20e29158fff9c2c5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c8245d1ca7f821eb1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca6218baf391ae6db : Rule (edge c6ced594553ecb3d9) :=
  labelled_rule c6ced594553ecb3d9 c4781a4657d72e7b6 c933c160b0a2cece4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c95b953d406f03aaa) (by decide) (by decide)

def c7b2baced793c5bd2 : Rule (edge c73e37a76cc883430) :=
  labelled_rule c73e37a76cc883430 c4781a4657d72e7b6 c6fba1069c4ec1dd6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @ca47d92ed1f911c95) (by decide) (by decide)

def ce9f5714c80b7c2e1 : Rule (edge cc8e2c5242b53af5a) :=
  labelled_rule cc8e2c5242b53af5a cf84302e9371dcdba c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c65918c02ac697e78) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9c589f6928b2cb54 : Rule (edge cc8e2c5242b53af5a) :=
  labelled_rule cc8e2c5242b53af5a c4781a4657d72e7b6 c8b00912fd05a124a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0]).get
    1 11 (by exact @cd06fbaed28e3fe49) (by exact @ca61db4c829951a05) (by decide) (by decide)

def c3f2b26771096d961 : Rule (edge c51f0c95b5546d059) :=
  labelled_rule c51f0c95b5546d059 c4781a4657d72e7b6 c6a27f08c53af7109 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @cd87f35df5413c4ea) (by decide) (by decide)

def cd24a5c2fcb64b37b : Rule (edge cbcb1cb312388397e) :=
  labelled_rule cbcb1cb312388397e c2d31476f3ce51d4d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ca1489def32d1f995) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1cb68100dced707d : Rule (edge cbcb1cb312388397e) :=
  labelled_rule cbcb1cb312388397e c4781a4657d72e7b6 ce5f35c3ef7e90f8e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c40fc17d18420205c) (by decide) (by decide)

theorem ccafac8a2218366c3 : Universal (edge cbc1735fb139a9c07) 17 :=
  LeafCertificates.relabel cbc1735fb139a9c07 c20e29158fff9c2c5 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4]).get false (by decide) (by decide) (by exact @c8245d1ca7f821eb1) (by decide)

theorem c766edbf9fc969c15 : Universal (edge ce44445b72b5762a3) 17 :=
  LeafCertificates.relabel ce44445b72b5762a3 c933c160b0a2cece4 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 4]).get false (by decide) (by decide) (by exact @c95b953d406f03aaa) (by decide)

def c609704d12e285bb5 : Rule (edge c5df0f22fb0e2f28e) :=
  labelled_rule c5df0f22fb0e2f28e c4781a4657d72e7b6 cad12ba9fe71f1d1f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @ce6b200d7a038b988) (by decide) (by decide)

theorem cf4d2b5deedec83fd : Universal (edge c0fdc9cd63547ed28) 13 :=
  LeafCertificates.relabel c0fdc9cd63547ed28 c4f1ba70635e6fc89 ([1, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]).get false (by decide) (by decide) (by exact @c46c778720743f6d7) (by decide)

theorem c1082cbc7847640db : Universal (edge ca5192d89a7c9ab17) 12 :=
  LeafCertificates.relabel ca5192d89a7c9ab17 c9f1cafa7408dfb38 ([4, 5, 6, 7, 1, 0, 2, 3, 8, 9]).get true (by decide) (by decide) (by exact @c3fec1635b579e5ff) (by decide)

theorem c4cf5cb54401d04ed : Universal (edge c4e26c3882a104f28) 18 :=
  LeafCertificates.relabel c4e26c3882a104f28 c2d31476f3ce51d4d ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15]).get false (by decide) (by decide) (by exact @ca1489def32d1f995) (by decide)

theorem c46454e431b8f3144 : Universal (edge c4b6e0617ffd2f07d) 18 :=
  LeafCertificates.relabel c4b6e0617ffd2f07d ce5f35c3ef7e90f8e ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 4, 14]).get false (by decide) (by decide) (by exact @c40fc17d18420205c) (by decide)

theorem c20db9c0442e49bac : Universal (edge c0ba50512f5ac9f8f) 20 :=
  combine_pieces c0ba50512f5ac9f8f c69d8d0d152c89ee5 cae77c5f32ce736ce ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6]).get
    12 13 (by exact @cc9f72d394a53c4be) (by exact @c269ef270b9f2d1d3) (by decide) (by decide)

def cb772ffbebd3350e4 : Rule (edge c177950112456ca6a) :=
  labelled_rule c177950112456ca6a c769cf6be2f717b1f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    12 0 (by exact @c7ef38c897609e5d0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdab35f3a9a996da7 : Universal (edge c2c66050ae14169d9) 21 :=
  combine_pieces c2c66050ae14169d9 c014a5221047c15a2 cae77c5f32ce736ce ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 13 (by exact @cc8b27ec988f3f5f0) (by exact @c269ef270b9f2d1d3) (by decide) (by decide)

def c79036baba1fe0c98 : Rule (edge c44a2e1bf24a6115a) :=
  labelled_rule c44a2e1bf24a6115a c6c314cb5c745b7a7 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    15 0 (by exact @c1188d85debd97792) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0004fd3b33c3413a : Rule (edge c75ecb4130a7052f0) :=
  labelled_rule c75ecb4130a7052f0 cdd78af3730ba1e2f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ca9eb1802ccb5cc54) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7f4de4317302acc8 : Rule (edge c1457790f735bbfc8) :=
  labelled_rule c1457790f735bbfc8 c18a19b75a5104fd3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cac0808dc3594e7f7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8f30ecf36c63517d : Rule (edge c1457790f735bbfc8) :=
  labelled_rule c1457790f735bbfc8 c4781a4657d72e7b6 c3cbc844b0ba688fc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 0, .inr (.inl 13)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @ca6ea23e4a8cbbb7c) (by decide) (by decide)

def c166870d90ec4466f : Rule (edge cb79a20b2e6209850) :=
  labelled_rule cb79a20b2e6209850 c0140b8abb7b67716 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    14 0 (by exact @c97db55fda3bca76a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8a19fd7dff0232c4 : Rule (edge cb79a20b2e6209850) :=
  labelled_rule cb79a20b2e6209850 c4781a4657d72e7b6 cc08c5106d71d9344 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 0, .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c288b771b4bf479d3) (by decide) (by decide)

theorem c2d777561f9cd0f97 : Universal (edge c3834ffedc02424f1) 13 :=
  LeafCertificates.relabel c3834ffedc02424f1 c4f1ba70635e6fc89 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @c46c778720743f6d7) (by decide)

def c18a67ef2501d1e7c : Rule (edge cb425748fb4890963) :=
  labelled_rule cb425748fb4890963 ced9c109b423f8c28 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @c5a0da2a8fd3f823b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3b4b12f0b79aede5 : Universal (edge ca03333474b81e06e) 8 :=
  by_window ([c6c34b9349a6845c2, c05ba1bc1c103eb11] : List (Rule (edge ca03333474b81e06e))).get 8 0 4 (by decide) (by decide)

theorem c33ab4d1a1c487680 : Universal (edge ceb34067857ab8f85) 12 :=
  LeafCertificates.relabel ceb34067857ab8f85 c5fe7407cc4bd797a ([4, 5, 6, 7, 1, 0, 2, 3, 8, 9]).get true (by decide) (by decide) (by exact @ca3335373f6aa1caf) (by decide)

theorem c67c688cd8034b749 : Universal (edge c82c4e084a7964eb2) 18 :=
  LeafCertificates.relabel c82c4e084a7964eb2 cdd78af3730ba1e2f ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4]).get false (by decide) (by decide) (by exact @ca9eb1802ccb5cc54) (by decide)

theorem c00a72f8e35bcbdfa : Universal (edge c76ca2a0d7426c5f6) 13 :=
  LeafCertificates.relabel c76ca2a0d7426c5f6 c4e3428bba522ac19 ([1, 2, 3, 4, 7, 8, 9, 10, 0, 5, 6]).get false (by decide) (by decide) (by exact @c3bd25ea0f722963d) (by decide)

def c5704c930d9f52eca : Rule (edge c7e3a9d4a84ea019d) :=
  labelled_rule c7e3a9d4a84ea019d c4781a4657d72e7b6 cef3b3b587e146004 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c7ca5c39b27d6ed52) (by decide) (by decide)

theorem c2930628c7cb03563 : Universal (edge c37c921cec05adb2f) 11 :=
  LeafCertificates.relabel c37c921cec05adb2f c05b01a9054ac4175 ([1, 0, 2, 5, 6, 7, 8, 3, 4]).get true (by decide) (by decide) (by exact @ceaa10362d3b57e52) (by decide)

def c5ea22597e1d3eb09 : Rule (edge ccdc95d1a65c6f410) :=
  labelled_rule ccdc95d1a65c6f410 c0f7ed1f8e98598bb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cfd66a7dd8d5c0e0d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0d6c5513bdbf8687 : Rule (edge c26115490bd6a5743) :=
  labelled_rule c26115490bd6a5743 ce9b910c4573b7f42 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c6565283e68125268) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c92b5d4dd2e9f7be5 : Rule (edge c26115490bd6a5743) :=
  labelled_rule c26115490bd6a5743 c4781a4657d72e7b6 ca2d277adfb1d62e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inr (.inl 8), .inr (.inl 9)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @cccd894d280017c41) (by decide) (by decide)

def c188b1eb74a05b8fe : Rule (edge cda3c8e7c3df8c05d) :=
  labelled_rule cda3c8e7c3df8c05d cce085569e9ff1978 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @c6b78725e14e5adc1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3bce482e153a731c : Rule (edge c863927c1a0d2aaa2) :=
  labelled_rule c863927c1a0d2aaa2 c09bf85249f773039 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 0 (by exact @cd8f0b21536ef56d1) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cc01f19e096fbe2ac : PortOrder.Rule (edge c7e3a9d4a84ea019d) :=
  PortOrder.labelled c7e3a9d4a84ea019d (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 14 16 13 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e3a9d4a84ea019d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(true,false), (false,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c620678de8aa11125 : PortOrder.Rule (edge c7e3a9d4a84ea019d) :=
  PortOrder.labelled c7e3a9d4a84ea019d (PortOrder.four 3 2 11 0) (PortOrder.four 3 2 13 0) (PortOrder.four 16 2 15 0)
    (PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) (PortOrder.four_bounds c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5 (by exact @c23283b870e88006f) (by exact @cdc2b1b079392c4a9) (by exact @c269ef270b9f2d1d3) (by exact @c7227043c9b76d235))
    cfa1e711bd5241892 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e3a9d4a84ea019d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c333a878e83ea8d96 c318e866e782d32cc cae77c5f32ce736ce c506505ea77394bb5) p)) (cfa1e711bd5241892 e.1) (cfa1e711bd5241892 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cc147a33b6031e56c : Universal (edge cc69edf312c47b698) 21 :=
  ScoreSeed.by_scores ([ce0f2619b23ba5642, c393b820e14d09433] : List (Rule (edge cc69edf312c47b698))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge cc69edf312c47b698) (E:=edge c8dac7523d4a753b5) (by decide) cf8ddba5b11cfbc9a (by decide))

def c763f266b524bb414 : Rule (edge c3d714f0133c1f235) :=
  labelled_rule c3d714f0133c1f235 c5e35df0add237a42 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c85ee37288291f4e7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccc92db7ba683d8d7 : Universal (edge cd935e10664b5cbe6) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd935e10664b5cbe6))).get ([c5061a9b1cda3aab7] : List (PortOrder.Rule (edge cd935e10664b5cbe6))).get 28 14 (by decide) (by decide) (by decide)

theorem c71221dd906cc391f : Universal (edge ce89f01dd01bda8fc) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce89f01dd01bda8fc))).get ([c5950fdfe6e0e5686] : List (PortOrder.Rule (edge ce89f01dd01bda8fc))).get 30 15 (by decide) (by decide) (by decide)

theorem c2327bb46bcd33321 : Universal (edge cac319a865cd4b3fb) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cac319a865cd4b3fb))).get ([c59b6369749201cb3] : List (PortOrder.Rule (edge cac319a865cd4b3fb))).get 32 16 (by decide) (by decide) (by decide)

theorem c08b675d59b05af3d : Universal (edge c07004cea76cf85de) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c07004cea76cf85de))).get ([c7f12f1700d53c9d4] : List (PortOrder.Rule (edge c07004cea76cf85de))).get 34 17 (by decide) (by decide) (by decide)

theorem c91eef965251a0b85 : Universal (edge c2cb8ff2c34435f86) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2cb8ff2c34435f86))).get ([cdcae2dcbf23d81aa] : List (PortOrder.Rule (edge c2cb8ff2c34435f86))).get 36 18 (by decide) (by decide) (by decide)

theorem cd8fbcfa4380bbe3e : Universal (edge ca2ab012814296af5) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca2ab012814296af5))).get ([cd1bfbb2d763d2073] : List (PortOrder.Rule (edge ca2ab012814296af5))).get 38 19 (by decide) (by decide) (by decide)

theorem ce1525551afcee2ee : Universal (edge c1031c25fe5f45b4d) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1031c25fe5f45b4d))).get ([c36a751a3d5387e99] : List (PortOrder.Rule (edge c1031c25fe5f45b4d))).get 40 20 (by decide) (by decide) (by decide)

def cd942ed68df957aed : Rule (edge c2145639a844fd97b) :=
  labelled_rule c2145639a844fd97b ce7cb87894e9f74ec c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c65f111f55724423c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6d8ace139d9b74c7 : Rule (edge c2145639a844fd97b) :=
  labelled_rule c2145639a844fd97b c506505ea77394bb5 c2089da57052e630a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cbe12824e97449ba6) (by decide) (by decide)

def cfd608add9c1f147b : Rule (edge c68cb637b25de4ff3) :=
  labelled_rule c68cb637b25de4ff3 cf4eeceb789e5da51 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c75d401b3b9f68667) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6a2542a47d5d4981 : Rule (edge c68cb637b25de4ff3) :=
  labelled_rule c68cb637b25de4ff3 c506505ea77394bb5 c82ad2d7cbc55d5f1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c9d4353ba6d616816) (by decide) (by decide)

theorem c7a25b180f31a7326 : Universal (edge cb60b09cc919998dc) 12 :=
  LeafCertificates.relabel cb60b09cc919998dc c9f1cafa7408dfb38 ([4, 5, 6, 7, 1, 0, 2, 3, 8, 9]).get false (by decide) (by decide) (by exact @c3fec1635b579e5ff) (by decide)

theorem c2d01edac2525b186 : Universal (edge c4ffc577d7078fad2) 20 :=
  combine_pieces c4ffc577d7078fad2 cc12a6fff8999a0b7 cf28ef7a57fd837fe ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @c998b26ae4c401cc9) (by exact @c50ecabe941d954c0) (by decide) (by decide)

def cd33d9761300820d2 : Rule (edge ce3ecf71c2aac6959) :=
  labelled_rule ce3ecf71c2aac6959 c506505ea77394bb5 cbf3e8e553ec6b825 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c9701fe9511ef25a1) (by decide) (by decide)

def c8191d7a2dea4e464 : Rule (edge c41d359ba132bcc9e) :=
  labelled_rule c41d359ba132bcc9e c506505ea77394bb5 ccd98f39f26f09a81 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ceb3d95c8084e4c1e) (by decide) (by decide)

def c6899146404bc952b : Rule (edge c1ade28b1c8fc1368) :=
  labelled_rule c1ade28b1c8fc1368 c506505ea77394bb5 c66e815cf8b6c642e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c7f9330e841a70d0a) (by decide) (by decide)

def cf18cec4d92537225 : Rule (edge cf8dedcbf1f856e09) :=
  labelled_rule cf8dedcbf1f856e09 c506505ea77394bb5 c7f4334ea6588381b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cea37c32f4fe40991) (by decide) (by decide)

theorem c98d538edd9b064b5 : Universal (edge c74a5ed8b4549628c) 14 :=
  combine_pieces c74a5ed8b4549628c c3adb420ef0525533 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 6 (by exact @c600e828d8f7722b9) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c6e8f47b59778ca61 : Rule (edge c808292fa740beb1a) :=
  labelled_rule c808292fa740beb1a c940e8277d8381b87 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ccb6f1ebc6b8b0866) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1ce216fc97b1cfc9 : Rule (edge c4324222dc680f01a) :=
  labelled_rule c4324222dc680f01a c490cae01e7646803 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c795ea1b351398a23) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca522767210723bc5 : Rule (edge c982dcffe89ee5711) :=
  labelled_rule c982dcffe89ee5711 c506505ea77394bb5 cefc703241dd59c99 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c1edee911c93511b5) (by decide) (by decide)

def c174d4dc8aec91fef : Rule (edge ce790f7197a42181e) :=
  labelled_rule ce790f7197a42181e cde800c8a85212029 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c6a514bdafc8e04da) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c192be7f8fe0011d9 : Rule (edge ce790f7197a42181e) :=
  labelled_rule ce790f7197a42181e c506505ea77394bb5 ca77da3ba544268c7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c502f8edc374ed73d) (by decide) (by decide)

def c2cba2d1ee7fe05ce : Rule (edge cff9eb1795b45b874) :=
  labelled_rule cff9eb1795b45b874 ca3be9b976bda90c4 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c2dab983db3a57526) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccda8dc6a6dea1ff9 : Universal (edge c064b18c4081fb0b5) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c064b18c4081fb0b5))).get ([cde221c4004f6b893] : List (PortOrder.Rule (edge c064b18c4081fb0b5))).get 28 14 (by decide) (by decide) (by decide)

theorem ce7280765b834c2ed : Universal (edge c8f065f7b3645997d) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8f065f7b3645997d))).get ([c47c563873a7694ed] : List (PortOrder.Rule (edge c8f065f7b3645997d))).get 30 15 (by decide) (by decide) (by decide)

theorem cd3afefaedff6c589 : Universal (edge cac38c0e6ee933ed2) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cac38c0e6ee933ed2))).get ([c0b39dc3a00129969] : List (PortOrder.Rule (edge cac38c0e6ee933ed2))).get 32 16 (by decide) (by decide) (by decide)

theorem c37e275254712cbb9 : Universal (edge c24674f8aa8c5b9df) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c24674f8aa8c5b9df))).get ([cb5b2614ed7241fed] : List (PortOrder.Rule (edge c24674f8aa8c5b9df))).get 34 17 (by decide) (by decide) (by decide)

theorem c97295f6c062c45ed : Universal (edge cbe09d27113865a01) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbe09d27113865a01))).get ([c305b65d1e2262938] : List (PortOrder.Rule (edge cbe09d27113865a01))).get 36 18 (by decide) (by decide) (by decide)

theorem c84bddac6d7afb26a : Universal (edge cd2c43d9398db73bc) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd2c43d9398db73bc))).get ([c2fcb10af911baba8] : List (PortOrder.Rule (edge cd2c43d9398db73bc))).get 38 19 (by decide) (by decide) (by decide)

theorem cb83fc9ad8da63a28 : Universal (edge c6f604ab1a0d25275) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6f604ab1a0d25275))).get ([ce48c15918c757d5b] : List (PortOrder.Rule (edge c6f604ab1a0d25275))).get 40 20 (by decide) (by decide) (by decide)

theorem c0a7f788601c3295a : Universal (edge c95948a23d8b88f52) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c95948a23d8b88f52))).get ([cc1f69f8b908fd829] : List (PortOrder.Rule (edge c95948a23d8b88f52))).get 42 21 (by decide) (by decide) (by decide)

theorem cecf03f185cd5ecb6 : Universal (edge c859c51c0fc0ba3c5) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c859c51c0fc0ba3c5))).get ([c5ef31b0ed94fdf2c, cf8738a513b1fdd27] : List (PortOrder.Rule (edge c859c51c0fc0ba3c5))).get 29 14 (by decide) (by decide) (by decide)

def c2f154b55dfdcbfe0 : Rule (edge c98b15649f596483e) :=
  labelled_rule c98b15649f596483e cbe94862ab972602b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c33722fd374f48bd8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce1af16de126be44b : Rule (edge c98b15649f596483e) :=
  labelled_rule c98b15649f596483e c506505ea77394bb5 ce47542032ae2d062 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c4e329c96d6b4ea94) (by decide) (by decide)

theorem c635f5458ecca9454 : Universal (edge cd947ae8258b97972) 19 :=
  combine_pieces cd947ae8258b97972 cc12a6fff8999a0b7 c9e2cf1bb5278f819 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9]).get
    12 12 (by exact @c998b26ae4c401cc9) (by exact @c679b91b0c93e5fb4) (by decide) (by decide)

theorem c825f591ed7046a8b : Universal (edge cb69d51f8099fb01d) 20 :=
  combine_pieces cb69d51f8099fb01d cc12a6fff8999a0b7 c12c14c9a5018381c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 8, .inr 9, .inr 10]).get
    12 13 (by exact @c998b26ae4c401cc9) (by exact @c4ad3226a56a898c1) (by decide) (by decide)

def c88888f772ba6549f : Rule (edge c21e46da64288e29e) :=
  labelled_rule c21e46da64288e29e c506505ea77394bb5 cba55ea37d000d5f7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cdb942ba7b0ee180f) (by decide) (by decide)

def cbb69f42d733a80cc : Rule (edge c757737daa955aa8a) :=
  labelled_rule c757737daa955aa8a c506505ea77394bb5 c59e741b52d341c07 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8c733381bf115696) (by decide) (by decide)

noncomputable def c65a85346d027630f : PortOrder.Rule (edge c784d9745aa97b1af) :=
  PortOrder.labelled c784d9745aa97b1af (PortOrder.four 0 12 3 0) (PortOrder.four 0 14 3 0) (PortOrder.four 0 14 15 0)
    (PortOrder.forests c506505ea77394bb5 c546d7d07dec5f6fb c333a878e83ea8d96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c546d7d07dec5f6fb c333a878e83ea8d96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2fc38fd2234308e7) (by exact @c23283b870e88006f) (by exact @c7227043c9b76d235))
    c3b03a072b45592b5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c784d9745aa97b1af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c546d7d07dec5f6fb c333a878e83ea8d96 c506505ea77394bb5) p)) (c3b03a072b45592b5 e.1) (c3b03a072b45592b5 e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c880be8f5c5c3eca6 : Universal (edge c0429f35d2695501d) 12 :=
  LeafCertificates.relabel c0429f35d2695501d cccbd120e27151e1b ([4, 5, 6, 7, 0, 1, 2, 3, 8, 9]).get true (by decide) (by decide) (by exact @ce5b78253f6eaa3f2) (by decide)

def cf503e319eb4f6ff7 : Rule (edge c2d6961b5c239b585) :=
  labelled_rule c2d6961b5c239b585 c1fac5cf12c5a8d92 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c03dd21a942bd0356) (by exact @c7227043c9b76d235) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

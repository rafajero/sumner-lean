import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c4dd0d28d170558dd : Universal (edge c4dfecaf4753da1ed) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4dfecaf4753da1ed))).get ([cb9986459c0cccf20] : List (PortOrder.Rule (edge c4dfecaf4753da1ed))).get 24 12 (by decide) (by decide) (by decide)

def c86e6566bbd628cef : Rule (edge c0d96cd11d5d134af) :=
  labelled_rule c0d96cd11d5d134af c891e24f3200d51f0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c0a4075ecfbec152e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce5dfd47348d02252 : Universal (edge c3520d49e72c04961) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3520d49e72c04961))).get ([c157772c9d462277a] : List (PortOrder.Rule (edge c3520d49e72c04961))).get 28 14 (by decide) (by decide) (by decide)

theorem c3ef98615f2c0cb94 : Universal (edge c60d1dc23f539567a) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c60d1dc23f539567a))).get ([ca48a84d0eb528c87] : List (PortOrder.Rule (edge c60d1dc23f539567a))).get 30 15 (by decide) (by decide) (by decide)

theorem c3d38807d2386cbd9 : Universal (edge c6e58bf6703caf622) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6e58bf6703caf622))).get ([cdeddcc4e2f5ca83d] : List (PortOrder.Rule (edge c6e58bf6703caf622))).get 32 16 (by decide) (by decide) (by decide)

def cc46a04d6597c0289 : Rule (edge c5ebfcd6d45ec0bfb) :=
  labelled_rule c5ebfcd6d45ec0bfb c506505ea77394bb5 c1ca2987786b6604a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c024e334aad052ef1) (by decide) (by decide)

noncomputable def ccd20532c9f46c97f : PortOrder.Rule (edge c04c46c2f933031cd) :=
  PortOrder.labelled c04c46c2f933031cd (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5b9e715a17270cd2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c5b9e715a17270cd2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c7fddbfce42c5b9d3) (by exact @c7227043c9b76d235))
    c164b4de16f41d8cb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c04c46c2f933031cd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c5b9e715a17270cd2 c506505ea77394bb5) p)) (c164b4de16f41d8cb e.1) (c164b4de16f41d8cb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7235f80d7a90f42b : Rule (edge cffa103db2123e42a) :=
  labelled_rule cffa103db2123e42a c506505ea77394bb5 cf9869f9eadcdbe65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @cf82e1b5b71dd1307) (by decide) (by decide)

def c78c13162f339c2ed : Rule (edge cc52507e4dfb74ac7) :=
  labelled_rule cc52507e4dfb74ac7 c506505ea77394bb5 cd489b6d24dd19f78 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c6ee5b1d799dbfc78) (by decide) (by decide)

theorem c8a2ee9c1251befea : Universal (edge cbf52bc829edbf465) 20 :=
  by_window ([c646a70127baf9b30] : List (Rule (edge cbf52bc829edbf465))).get 20 0 10 (by decide) (by decide)

theorem ccf1393bdb8d7aad6 : Universal (edge c1e41cb5739da64ca) 17 :=
  combine_pieces c1e41cb5739da64ca ce9a9fe1773e586bb c0b2bbbad1b2b27e0 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ce3ccd51c0f0b29af) (by exact @c4d04ee2c9f8d0b4f) (by decide) (by decide)

theorem c9c1c655d7269af18 : Universal (edge c8342a5b5df165946) 18 :=
  by_window ([c88ad3ce4ed44d831] : List (Rule (edge c8342a5b5df165946))).get 18 0 9 (by decide) (by decide)

theorem c0b974473e8caba4c : Universal (edge c110af41c044290ea) 18 :=
  combine_pieces c110af41c044290ea ccb075213b30108c0 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @c2a7201ed03bed864) (by exact @c68464053bd157197) (by decide) (by decide)

theorem cbe4a201bf8452c0b : Universal (edge cfddf6a84e2cacf86) 19 :=
  combine_pieces cfddf6a84e2cacf86 c1cf5b1ec8ad8fc58 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c60530594dc3b2608) (by exact @c68464053bd157197) (by decide) (by decide)

noncomputable def c9e367929166f4bd8 : PortOrder.Rule (edge c98a3cbfa22b7804f) :=
  PortOrder.labelled c98a3cbfa22b7804f (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c097cd0104c7f7c13 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c097cd0104c7f7c13 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ca22ed82943ad02bc) (by exact @c7227043c9b76d235))
    c695664a086de489a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c98a3cbfa22b7804f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c097cd0104c7f7c13 c506505ea77394bb5) p)) (c695664a086de489a e.1) (c695664a086de489a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c8550412891679da3 : Rule (edge c64046fe089281e2f) :=
  labelled_rule c64046fe089281e2f c7dcc26943a5a1345 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 0 (by exact @cf0e049f1d5cd0e6d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c110acec10814dfea : Universal (edge cb48a54b09c22d2d8) 16 :=
  combine_pieces cb48a54b09c22d2d8 cc41115d31640a09c c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 1 (by exact @c531d89ddfd732936) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c93ef76c701161984 : Universal (edge c0c45fca790d3561d) 17 :=
  by_window ([cd81ffbee6eb3d540] : List (Rule (edge c0c45fca790d3561d))).get 17 8 1 (by decide) (by decide)

theorem cca6c97a382befc21 : Universal (edge c8d09f03e8ac59138) 19 :=
  by_window ([c570eb3aedbbcd4fb] : List (Rule (edge c8d09f03e8ac59138))).get 19 9 1 (by decide) (by decide)

def c67d41ad83ebd56e1 : Rule (edge c2de7984790cc8f3e) :=
  labelled_rule c2de7984790cc8f3e c475d0101291be9db c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ca1ad4a3b15a3474e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c34127e0d125b13e0 : Rule (edge caafd38a4ee4edf59) :=
  labelled_rule caafd38a4ee4edf59 c2f71bf8341c4a3b1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cbec87558afc832e2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c31a88c7529f49efb : Universal (edge c59e728f6f1e00491) 13 :=
  by_window ([c382a30c818577bd2, cbd0a0a97c02b689a] : List (Rule (edge c59e728f6f1e00491))).get 13 4 0 (by decide) (by decide)

def ce3a81909dfce89de : Rule (edge c71cb3d2b7b30b9ce) :=
  labelled_rule c71cb3d2b7b30b9ce cf26ba0c2437c34c3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    14 0 (by exact @c0895007d6e718710) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce3d725760fbc153c : Rule (edge c71cb3d2b7b30b9ce) :=
  labelled_rule c71cb3d2b7b30b9ce c4038fb9b25c265fd c07e99a2341da8117 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @ce7589ab2243a38fc) (by decide) (by decide)

noncomputable def cee088a3ae8dec2dd : PortOrder.Rule (edge ccd8ddf4ff26cae4b) :=
  PortOrder.labelled ccd8ddf4ff26cae4b (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb4a8165d64f814f5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cb4a8165d64f814f5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c7378c763464b9f60) (by exact @c7227043c9b76d235))
    c695664a086de489a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccd8ddf4ff26cae4b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cb4a8165d64f814f5 c506505ea77394bb5) p)) (c695664a086de489a e.1) (c695664a086de489a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c63e90d05becf4dc3 : Rule (edge cef5e15641f4e91c5) :=
  labelled_rule cef5e15641f4e91c5 c2049cd9cdca243ca c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    13 0 (by exact @c96b5e99e80e83109) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c78fb8be97969d509 : Universal (edge ca2bb61f200a52868) 17 :=
  by_window ([c69a12c428fc497f9] : List (Rule (edge ca2bb61f200a52868))).get 17 7 2 (by decide) (by decide)

def cb6ed2b85a54b3646 : Rule (edge cfa556f3abea5571a) :=
  labelled_rule cfa556f3abea5571a c85cf9494f68a28a4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cc7521b6395e3a666) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def cca0539bc5ffca788 : PortOrder.Rule (edge c6ebda6ba9afdb208) :=
  PortOrder.labelled c6ebda6ba9afdb208 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c214a6296232cbfa3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c214a6296232cbfa3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c029d5e3cfb604634) (by exact @c7227043c9b76d235))
    c695664a086de489a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6ebda6ba9afdb208.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c214a6296232cbfa3 c506505ea77394bb5) p)) (c695664a086de489a e.1) (c695664a086de489a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c95ec20a53d489356 : Universal (edge c79c1ba42a2237d4c) 17 :=
  by_window ([ca9534b324f16abf9] : List (Rule (edge c79c1ba42a2237d4c))).get 17 5 4 (by decide) (by decide)

theorem c96b69cde6ba01b76 : Universal (edge c362ab4eced231021) 15 :=
  by_window ([cb639fbfa39a3b8d4] : List (Rule (edge c362ab4eced231021))).get 15 3 5 (by decide) (by decide)

theorem c328ecb98a8233b29 : Universal (edge c696da4b7337e89d2) 16 :=
  combine_pieces c696da4b7337e89d2 c5920c1f4104867f2 c34ba30f442938e5f ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 8 (by exact @c7bcb334011092782) (by exact @c01bcb706a58a93a0) (by decide) (by decide)

def cef48b3d29319f6e0 : Rule (edge c73fd7d8dbb23476a) :=
  labelled_rule c73fd7d8dbb23476a c3755ddb3152122ab c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @cc1f78b27f3b68457) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c290158457b2b71a5 : Universal (edge cd157e67521088db0) 12 :=
  by_window ([cfca8dc62aa472d9b, ced4296fdec32275f] : List (Rule (edge cd157e67521088db0))).get 12 4 0 (by decide) (by decide)

noncomputable def c29c9c3b12edd4e10 : PortOrder.Rule (edge c1cfbe2f68ae274c1) :=
  PortOrder.labelled c1cfbe2f68ae274c1 (PortOrder.four 0 3 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb183037b701d486f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cb183037b701d486f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cb8e8a5dbc017b9da) (by exact @c7227043c9b76d235))
    c7314234d0af21399 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1cfbe2f68ae274c1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cb183037b701d486f c506505ea77394bb5) p)) (c7314234d0af21399 e.1) (c7314234d0af21399 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd4d2c8ac08f68e54 : PortOrder.Rule (edge c5dfcc525b220da7f) :=
  PortOrder.labelled c5dfcc525b220da7f (PortOrder.four 0 3 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c02eb9aa4a745753a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c02eb9aa4a745753a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @ca9a677ab2725dde1) (by exact @c7227043c9b76d235))
    cd11e11e7d7a733fb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5dfcc525b220da7f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c02eb9aa4a745753a c506505ea77394bb5) p)) (cd11e11e7d7a733fb e.1) (cd11e11e7d7a733fb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c71245365c570d9f8 : Universal (edge cb8baf8030c9ee437) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb8baf8030c9ee437))).get ([c2e31337d5fcd0c2f, c09b381db82407776] : List (PortOrder.Rule (edge cb8baf8030c9ee437))).get 32 16 (by decide) (by decide) (by decide)

def cbe1c56286e2af63a : Rule (edge ce3791dfb46f8b5df) :=
  labelled_rule ce3791dfb46f8b5df c8a58a620064a6b0b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c4231120b5240f4fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd8cc5cce188ebfa8 : Universal (edge c6c3f2b04ab1b9833) 10 :=
  LeafCertificates.relabel c6c3f2b04ab1b9833 ccb075213b30108c0 ([1, 0, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c2a7201ed03bed864) (by decide)

noncomputable def c99661866b20be367 : PortOrder.Rule (edge c6d1e29b939d94402) :=
  PortOrder.labelled c6d1e29b939d94402 (PortOrder.four 0 3 14 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 18 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5a1288ef5df06020 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c5a1288ef5df06020 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c559aae6914f079d1) (by exact @c7227043c9b76d235))
    ca0114ac986ebf26b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d1e29b939d94402.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c5a1288ef5df06020 c506505ea77394bb5) p)) (ca0114ac986ebf26b e.1) (ca0114ac986ebf26b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3ca6f90688c69394 : PortOrder.Rule (edge c6d1e29b939d94402) :=
  PortOrder.labelled c6d1e29b939d94402 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5b9e715a17270cd2 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c5b9e715a17270cd2 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c7fddbfce42c5b9d3) (by exact @c7227043c9b76d235))
    c7a190e0955606f20 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6d1e29b939d94402.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5b9e715a17270cd2 c506505ea77394bb5) p)) (c7a190e0955606f20 e.1) (c7a190e0955606f20 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c36186f8c28916b6c : Universal (edge c887b73ee979f0159) 17 :=
  combine_pieces c887b73ee979f0159 c7f26bb9220e70106 c0b2bbbad1b2b27e0 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @c4d04ee2c9f8d0b4f) (by decide) (by decide)

def c4c78dc15c14c4aab : Rule (edge c8bc0d90556870594) :=
  labelled_rule c8bc0d90556870594 c506505ea77394bb5 cffdf83348424a070 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ca3659f7086009ce8) (by decide) (by decide)

theorem c17d3f1d623fd0538 : Universal (edge c2a1b92b0122188a9) 18 :=
  combine_pieces c2a1b92b0122188a9 ccb075213b30108c0 ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @c2a7201ed03bed864) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem c5f33fd12c47d6e42 : Universal (edge cba13ca10ec862fd8) 19 :=
  combine_pieces cba13ca10ec862fd8 c1cf5b1ec8ad8fc58 ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c60530594dc3b2608) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

def c52a79307562202fd : Rule (edge c53f7fccb5829264e) :=
  labelled_rule c53f7fccb5829264e c8b5f15f3ac4751ca c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c6bf1e2867ed3263c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c97229218793e1ee2 : Rule (edge c9b4eeaea80f09453) :=
  labelled_rule c9b4eeaea80f09453 c10918b4a596ae95a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c719be7855cab0c2c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7bdd887f44ad4038 : Rule (edge c62184c68ff890d51) :=
  labelled_rule c62184c68ff890d51 c793c3396a8458488 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c06ef38310f808acf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c299dd2a3feace20e : Rule (edge ceb989208f5822c67) :=
  labelled_rule ceb989208f5822c67 cca49c5675b4d08f4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c3fb0b5afe852f4c2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7154032c272b26e0 : Rule (edge c8d0c1726607666aa) :=
  labelled_rule c8d0c1726607666aa cf8db6855c4f9470d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c4b9255cbb5e1d060) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c218accd25b4ede44 : Rule (edge c4ac4039edefebcb2) :=
  labelled_rule c4ac4039edefebcb2 c506505ea77394bb5 c0370398792e5046b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c352e027a0901ddfe) (by decide) (by decide)

def c380281cd118c3557 : Rule (edge cf4902d6a8cc42678) :=
  labelled_rule cf4902d6a8cc42678 c506505ea77394bb5 cb02080fb55e5eb51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c384d8f10466bcd4c) (by decide) (by decide)

def ce9888afa3c66f4f2 : Rule (edge c92bb701aa1eaebb0) :=
  labelled_rule c92bb701aa1eaebb0 cdcafe68129452201 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    13 0 (by exact @c3535b99e2948d220) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c80d48bcb52c0674f : Universal (edge cd89c2dcc67e32504) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd89c2dcc67e32504))).get ([c536329cc1b7672a9] : List (PortOrder.Rule (edge cd89c2dcc67e32504))).get 28 14 (by decide) (by decide) (by decide)

theorem c9055dada686cac79 : Universal (edge c20b2a541651ff80e) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c20b2a541651ff80e))).get ([c01439dd15b49dfe3] : List (PortOrder.Rule (edge c20b2a541651ff80e))).get 30 15 (by decide) (by decide) (by decide)

noncomputable def c9aada2945dbd8217 : PortOrder.Rule (edge cbcc8636216fce5f9) :=
  PortOrder.labelled cbcc8636216fce5f9 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7dcc313dcaf46c7f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c7dcc313dcaf46c7f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c3f6ab4de2153b0ef) (by exact @c7227043c9b76d235))
    c6aa4121765a6bb8e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbcc8636216fce5f9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c7dcc313dcaf46c7f c506505ea77394bb5) p)) (c6aa4121765a6bb8e e.1) (c6aa4121765a6bb8e e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cface98fe745e6145 : PortOrder.Rule (edge c57d0dfabeaed50d9) :=
  PortOrder.labelled c57d0dfabeaed50d9 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c57601b1c3f25b1a7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c57601b1c3f25b1a7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cb319d5244b306561) (by exact @c7227043c9b76d235))
    c164b4de16f41d8cb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c57d0dfabeaed50d9.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c57601b1c3f25b1a7 c506505ea77394bb5) p)) (c164b4de16f41d8cb e.1) (c164b4de16f41d8cb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c55209681f088a7fc : Rule (edge c6e13a180672fba1c) :=
  labelled_rule c6e13a180672fba1c c506505ea77394bb5 cbb81b0b9406bb23c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c42bdcdc8c2be8d6e) (by decide) (by decide)

theorem c5dc6ef16e5ea0e62 : Universal (edge cfc857e838eb5b67e) 17 :=
  combine_pieces cfc857e838eb5b67e ce9a9fe1773e586bb cb00aa8a1d377d21b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ce3ccd51c0f0b29af) (by exact @cd0f5570ae0ce007a) (by decide) (by decide)

theorem c95627e099e7fa4d5 : Universal (edge cc704fa3caf3e1f15) 18 :=
  by_window ([cfd29e912c528258d] : List (Rule (edge cc704fa3caf3e1f15))).get 18 0 9 (by decide) (by decide)

theorem c7e96da007f605aac : Universal (edge c1559c7adcc0f7be9) 18 :=
  combine_pieces c1559c7adcc0f7be9 ccb075213b30108c0 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @c2a7201ed03bed864) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c284ac87b680aa6da : Universal (edge c4741e996efb2486e) 19 :=
  combine_pieces c4741e996efb2486e c1cf5b1ec8ad8fc58 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c60530594dc3b2608) (by exact @caebbbf057151104b) (by decide) (by decide)

def ca25e29f912034875 : Rule (edge c25f8c332428b7189) :=
  labelled_rule c25f8c332428b7189 c506505ea77394bb5 c56ecda93866a6f62 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c9cc8bc34db8b356b) (by decide) (by decide)

def c08cdc746b7202305 : Rule (edge c17697cd87351b6cf) :=
  labelled_rule c17697cd87351b6cf c007465272cc4e781 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c4acb942c7ca1b47e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce067009a42dcbd61 : Rule (edge c9d0527cc4234469d) :=
  labelled_rule c9d0527cc4234469d c506505ea77394bb5 c26cf097fb103e210 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c76c944a92a3887af) (by decide) (by decide)

def cf3af4851f172a617 : Rule (edge c3adc3a51f5ef20b7) :=
  labelled_rule c3adc3a51f5ef20b7 c17d39e61c025874e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c8cc10a43d396a810) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3eed62a389b6ba06 : Rule (edge cf198b25b02367e28) :=
  labelled_rule cf198b25b02367e28 c91a9a37b9bad9281 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c9feb896bec6a8b39) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9d2695b0266e6ca6 : Rule (edge ca997ed49cf92c73f) :=
  labelled_rule ca997ed49cf92c73f c506505ea77394bb5 c6b105a416f0039c8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb78695d5745824d4) (by decide) (by decide)

def c0bbac3fcb752beac : Rule (edge c1adcc1814e0bb7e9) :=
  labelled_rule c1adcc1814e0bb7e9 c41c56dc63f3b00b4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cae51830c2449e556) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c90cffd45ba86a2fa : Rule (edge c81be265d0fb9a0fa) :=
  labelled_rule c81be265d0fb9a0fa c506505ea77394bb5 ca4201dc25b374571 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c9604e54548962300) (by decide) (by decide)

def c028395d87ba1506d : Rule (edge c7b754f1e0708c543) :=
  labelled_rule c7b754f1e0708c543 cb63ca1a3898f636e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c1197f891a0ad6e64) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca79a0ef6c77965b4 : Rule (edge c9cabb513db3437f1) :=
  labelled_rule c9cabb513db3437f1 c333a878e83ea8d96 ce47ecd68a1f8390c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c5445c62b48a290f3) (by decide) (by decide)

theorem c8aa9f47a2a1ed607 : Universal (edge cd7fd3e35ec8a404d) 14 :=
  combine_pieces cd7fd3e35ec8a404d c93b14bb413803bef cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6]).get
    11 7 (by exact @ca8cc91cba6c44042) (by exact @c6d0ac189fb348430) (by decide) (by decide)

def c6f3083f6ab7e0ab3 : Rule (edge cc2004a642875c8f3) :=
  labelled_rule cc2004a642875c8f3 c3a1aeaaf7bcfc097 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c0ab575c2d01745b6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def caa335392a385c4d8 : Rule (edge c88231e3916e0bffc) :=
  labelled_rule c88231e3916e0bffc c4038fb9b25c265fd ce47ecd68a1f8390c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c5445c62b48a290f3) (by decide) (by decide)

theorem c392f4e6c11198586 : Universal (edge cc4135d9009cb13bf) 13 :=
  LeafCertificates.relabel cc4135d9009cb13bf c5920c1f4104867f2 ([2, 1, 0, 5, 6, 3, 4, 7]).get true (by decide) (by decide) (by exact @c7bcb334011092782) (by decide)

def caec7ea8beb1152b2 : Rule (edge ccd10b8e0e5131400) :=
  labelled_rule ccd10b8e0e5131400 c333a878e83ea8d96 c37646cda7d8c0b58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c873c5fe70adf1cbd) (by decide) (by decide)

theorem c5eab68b0dcaed403 : Universal (edge c428ec354c3ea5f8c) 15 :=
  combine_pieces c428ec354c3ea5f8c c5920c1f4104867f2 cfbb457d060ee95f4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7]).get
    13 7 (by exact @c7bcb334011092782) (by exact @c6d0ac189fb348430) (by decide) (by decide)

theorem cf74e4138d4b088fe : Universal (edge cd9cb057ac5fb72eb) 12 :=
  by_window ([cddd5c8ad92fea4b5, c511de129ab29188b] : List (Rule (edge cd9cb057ac5fb72eb))).get 12 4 0 (by decide) (by decide)

theorem c36f15e8a3242af5f : Universal (edge cbe09fde1a6262b37) 13 :=
  LeafCertificates.relabel cbe09fde1a6262b37 c891e24f3200d51f0 ([2, 12, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1]).get true (by decide) (by decide) (by exact @c0a4075ecfbec152e) (by decide)

def cf87d7ac8b04a8449 : Rule (edge cf23945dc5d8d76c5) :=
  labelled_rule cf23945dc5d8d76c5 c07e655325636667d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c18b8debaa39fdb3d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2ec518c1e9a89758 : Rule (edge c6b820b368977436c) :=
  labelled_rule c6b820b368977436c c8f3a03dbbd685f5f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cfe740059fafa33de) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3c87980550562b13 : Rule (edge c3d0664fe1e8e18ab) :=
  labelled_rule c3d0664fe1e8e18ab c59874480bd7fcd75 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c0a03e23cb6331841) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c50a8a3595b55d555 : Rule (edge c96ff58407d940e54) :=
  labelled_rule c96ff58407d940e54 c506505ea77394bb5 c358fd282ebf20643 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c28fe4c45faec73df) (by decide) (by decide)

theorem c12ad1893af42e5c6 : Universal (edge c634c63154f912ddf) 17 :=
  combine_pieces c634c63154f912ddf c7f26bb9220e70106 cb00aa8a1d377d21b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 12 (by exact @ccc703347109a2ab0) (by exact @cd0f5570ae0ce007a) (by decide) (by decide)

theorem c102284116d9ba273 : Universal (edge c1dd0aae2ca831845) 18 :=
  combine_pieces c1dd0aae2ca831845 ccb075213b30108c0 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 11 (by exact @c2a7201ed03bed864) (by exact @c1fc7839e952043b9) (by decide) (by decide)

theorem cf2fdd10485cdab7b : Universal (edge c2146322074d414db) 19 :=
  combine_pieces c2146322074d414db c1cf5b1ec8ad8fc58 cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 11 (by exact @c60530594dc3b2608) (by exact @c1fc7839e952043b9) (by decide) (by decide)

def ccc9837bac54a57c4 : Rule (edge ce58ac5c82aabc6fc) :=
  labelled_rule ce58ac5c82aabc6fc cd801021340a390ea c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c60ca1d5076fe6bcf) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5be10f4119298d22 : Rule (edge c30ee9caa9d5b69c0) :=
  labelled_rule c30ee9caa9d5b69c0 c764e60e81e8b8fe4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c438172ada27d8fb8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2110590a34750c52 : Rule (edge caac4a31179d277f5) :=
  labelled_rule caac4a31179d277f5 cfe9366bcf034722d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c2419a22ffa961b08) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c827a139debc88cdc : Rule (edge c9a838b79ae616358) :=
  labelled_rule c9a838b79ae616358 c4769fad1feb54d45 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c48bbd3f8816c0d9c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c196336c51a6a6aa8 : Rule (edge c295c8aa767693dbe) :=
  labelled_rule c295c8aa767693dbe c2e08e1a70d938f1a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c452da2198e46c408) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca09803461ee11242 : Rule (edge c5187f5b9d7047be1) :=
  labelled_rule c5187f5b9d7047be1 c39d7fcd1aab77e11 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c1cd61c55a49e509b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0591754711273913 : Rule (edge c5187f5b9d7047be1) :=
  labelled_rule c5187f5b9d7047be1 c506505ea77394bb5 c5b3b28f5bd143b0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @ca87b4882fb00d3cb) (by decide) (by decide)

theorem c05f3578ca71361f4 : Universal (edge c6f255d8c9027dbed) 11 :=
  by_window ([c4716485e5eae85a2, c390f5ea73e1714cb] : List (Rule (edge c6f255d8c9027dbed))).get 11 0 4 (by decide) (by decide)

theorem cd9ef7fc85fce0c0c : Universal (edge c4ebc77b695fb7bc1) 13 :=
  combine_pieces c4ebc77b695fb7bc1 ce9a9fe1773e586bb c09e6d349497ef575 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 7]).get
    8 8 (by exact @ce3ccd51c0f0b29af) (by exact @cf515499be5b51687) (by decide) (by decide)

noncomputable def cac9209a8cb6f565a : PortOrder.Rule (edge c0a5685d5e5e0d5ae) :=
  PortOrder.labelled c0a5685d5e5e0d5ae (PortOrder.four 0 4 9 0) (PortOrder.four 0 4 10 0) (PortOrder.four 0 13 10 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cfa07bfd87acd7bbf c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cfa07bfd87acd7bbf c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c304709cba856f1a3) (by exact @c7227043c9b76d235))
    c3e20283ed370671d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0a5685d5e5e0d5ae.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cfa07bfd87acd7bbf c506505ea77394bb5) p)) (c3e20283ed370671d e.1) (c3e20283ed370671d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c455cdd5392aa09a7 : PortOrder.Rule (edge cd0a871443c01d51c) :=
  PortOrder.labelled cd0a871443c01d51c (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 11 0) (PortOrder.four 0 14 11 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c71affc2d9ebc530c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c71affc2d9ebc530c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c6ead0ae2929a51c2) (by exact @c7227043c9b76d235))
    c458018ad5005e214 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd0a871443c01d51c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c71affc2d9ebc530c c506505ea77394bb5) p)) (c458018ad5005e214 e.1) (c458018ad5005e214 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6d1ab27ae870f9e3 : PortOrder.Rule (edge ca38744c524575037) :=
  PortOrder.labelled ca38744c524575037 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 15 12 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cda25ec7e16fb1d01 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd cda25ec7e16fb1d01 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cbdb7a33a1a2e0b55) (by exact @c7227043c9b76d235))
    c6aa4121765a6bb8e (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca38744c524575037.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd cda25ec7e16fb1d01 c506505ea77394bb5) p)) (c6aa4121765a6bb8e e.1) (c6aa4121765a6bb8e e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5665ca82ee0051bf : PortOrder.Rule (edge cf1b537eefe2bea0e) :=
  PortOrder.labelled cf1b537eefe2bea0e (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c12ecc6467095f8e4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c12ecc6467095f8e4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c0865c92a0aac52f6) (by exact @c7227043c9b76d235))
    c164b4de16f41d8cb (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf1b537eefe2bea0e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c12ecc6467095f8e4 c506505ea77394bb5) p)) (c164b4de16f41d8cb e.1) (c164b4de16f41d8cb e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb2d8d0798cef3c69 : Universal (edge c799c2a9c2039b151) 8 :=
  by_window ([ce8099ae554633152, ca351a5d2ed17de0d] : List (Rule (edge c799c2a9c2039b151))).get 8 0 4 (by decide) (by decide)

theorem c9caf94b3a7b3209e : Universal (edge ca5bfb18f48cde0c4) 16 :=
  combine_pieces ca5bfb18f48cde0c4 ce9a9fe1773e586bb cf5354596615ce5ba ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 11 (by exact @ce3ccd51c0f0b29af) (by exact @cefe5c76bdd2e48f2) (by decide) (by decide)

theorem ced35cd7b3b5cdd62 : Universal (edge cf7577fc022894bd8) 16 :=
  by_window ([c5632244a39806578, cd1717faf2c3af44c] : List (Rule (edge cf7577fc022894bd8))).get 16 0 8 (by decide) (by decide)

def c7d66dc3eac6b98d5 : Rule (edge c5bf094dd8bfd1530) :=
  labelled_rule c5bf094dd8bfd1530 c506505ea77394bb5 c843e2178a7bbc7de ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ceebead7f13d30769) (by decide) (by decide)

theorem c5082f7b877e1acb9 : Universal (edge cc37a004a935797b1) 17 :=
  combine_pieces cc37a004a935797b1 ccb075213b30108c0 ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6]).get
    10 10 (by exact @c2a7201ed03bed864) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem cd630ed4285a738df : Universal (edge cc28c76383c1a9c1d) 18 :=
  combine_pieces cc28c76383c1a9c1d c1cf5b1ec8ad8fc58 ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7]).get
    12 10 (by exact @c60530594dc3b2608) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem cebb1da8e820cb6ab : Universal (edge c7124ec7953ca1e8d) 17 :=
  ScoreSeed.by_scores ([cd91f10ce27d1304f, c91fd1e2f637d3694] : List (Rule (edge c7124ec7953ca1e8d))).get 17 7 8 (by decide) c59025bebe8dc364a

def caa3f5a7238f8e74f : Rule (edge ce7f72c91f4b7823a) :=
  labelled_rule ce7f72c91f4b7823a cce1da5adb9e955d1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cb02144901e06f741) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c54a2e91c7d08e514 : Rule (edge c2b44bf1151dd8f79) :=
  labelled_rule c2b44bf1151dd8f79 c333a878e83ea8d96 c8e97f942233fd057 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c682204822f707709) (by decide) (by decide)

def ccf72ecccb4045e30 : Rule (edge c042b56194fa76b97) :=
  labelled_rule c042b56194fa76b97 c8de3c7aeb8c7264b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c37c56364af9e8c08) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2a8cd4bd7bf7286c : Rule (edge cb49cd43966169922) :=
  labelled_rule cb49cd43966169922 caae68fb6f26b8625 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ce3f4c833e1b16ec1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7a887ef50362a138 : Rule (edge c47f1965202715c84) :=
  labelled_rule c47f1965202715c84 c439aaaefd103857e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c71f015cc8512bc27) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc42704dc97776b91 : Rule (edge c298dd55036145811) :=
  labelled_rule c298dd55036145811 c24ec3b48da5555b2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cba1a76d45a663bea) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc7f409e4c55bf043 : Universal (edge c2b53120efbd7aed7) 7 :=
  by_window ([c06b26002c2a93a87, c70ff647fbcd4c797] : List (Rule (edge c2b53120efbd7aed7))).get 7 1 2 (by decide) (by decide)

def c2964eef8d65eaabc : Rule (edge c0b59bc8fe857233a) :=
  labelled_rule c0b59bc8fe857233a c506505ea77394bb5 c03b792fb54f99afa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cdf971e59010b354f) (by decide) (by decide)

def cd5904e9b2bfd1fdb : Rule (edge c8dd11ba22e8fda82) :=
  labelled_rule c8dd11ba22e8fda82 cda6eb0b09a63f0ab c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @cea81fd4dff9b737c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbf765535f927147b : Rule (edge c0f1d05eb4b4b5244) :=
  labelled_rule c0f1d05eb4b4b5244 c506505ea77394bb5 c2c4e8172f1c0c31e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @caad2e62727bf0e02) (by decide) (by decide)

def c6ece628aa438d26a : Rule (edge c529d5f621b76d76c) :=
  labelled_rule c529d5f621b76d76c c854ace0f606ea32e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c7fa82ee7ff2794d2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8139d8f4ca39a1ec : Rule (edge cc8529362840c2b67) :=
  labelled_rule cc8529362840c2b67 c506505ea77394bb5 c4a9393da900be820 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c619b00752c6f4343) (by decide) (by decide)

theorem c45ff22856c6dcdde : Universal (edge c71b571141d3a40b4) 10 :=
  LeafCertificates.relabel c71b571141d3a40b4 c37646cda7d8c0b58 ([1, 0, 3, 4, 5, 6, 2, 7, 8, 9]).get true (by decide) (by decide) (by exact @c873c5fe70adf1cbd) (by decide)

def c98aa43df7e28510c : Rule (edge cc8792e6c04424349) :=
  labelled_rule cc8792e6c04424349 c506505ea77394bb5 c7714ddb3da39782a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c0887873c0f8849bb) (by decide) (by decide)

def ce6390302a96c98c5 : Rule (edge c39efeaa98b4e0e9f) :=
  labelled_rule c39efeaa98b4e0e9f c506505ea77394bb5 c2c500ea4e69ad331 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c9c840e52672f0688) (by decide) (by decide)

def cef774c37edec18a6 : Rule (edge cd2e8a4437a3ac5c9) :=
  labelled_rule cd2e8a4437a3ac5c9 cd999185090900ef6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c84c6fbe0af2e2537) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c33bb640c5a97a604 : Universal (edge c9d600f894d57c86a) 7 :=
  by_window ([c15b29ba39aa894ab, c8ebe46e7b1566a1d, c792aad408a08ee91] : List (Rule (edge c9d600f894d57c86a))).get 7 1 3 (by decide) (by decide)

def c95b77e77157756ff : Rule (edge ce2f766f3965de638) :=
  labelled_rule ce2f766f3965de638 c506505ea77394bb5 c6ab0015bd0a80c81 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c5fd3cbe875b839ce) (by decide) (by decide)

def cde3cf0ed86cc0db9 : Rule (edge c3ced39baa63b33c1) :=
  labelled_rule c3ced39baa63b33c1 c05497c198a00c530 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cd8ca3d202c35dc6d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cea7cef40601bcac0 : Universal (edge c3782915105e7e428) 12 :=
  by_window ([c6f58968a7995d4e8, c15d4bf18a5d47868, c9d4e46aea3b690ae] : List (Rule (edge c3782915105e7e428))).get 12 4 0 (by decide) (by decide)

noncomputable def cf7df7f24d7a45651 : PortOrder.Rule (edge cc0ca286785bd6243) :=
  PortOrder.labelled cc0ca286785bd6243 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 cf343a7a71494b4b7 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 cf343a7a71494b4b7 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @cc3b909a1e5bebe02) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc0ca286785bd6243.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 cf343a7a71494b4b7 c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c7328c42b6619a465 : Rule (edge c21f1cd413ef535d7) :=
  labelled_rule c21f1cd413ef535d7 c2e9bd6e971b3f64f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c2f3395b5a753a47d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c37044016cb5aeffc : Rule (edge ca5c5827e62772986) :=
  labelled_rule ca5c5827e62772986 c5ce07f25c32272f6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c1ba4a77a122e6477) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce05f521331a77fa3 : Rule (edge c6913c19c9a9957fa) :=
  labelled_rule c6913c19c9a9957fa c333a878e83ea8d96 cc3ffb705c68eb4eb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c2ab59dd19dccb297) (by decide) (by decide)

theorem c1e1fde2794a7e4d5 : Universal (edge c386e92ceb651f8fa) 9 :=
  by_window ([c7f23d66358415adc, c67e1a49ef259cc41, cbb3c864fdeb38237] : List (Rule (edge c386e92ceb651f8fa))).get 9 1 4 (by decide) (by decide)

theorem cbc2e149be66b2a55 : Universal (edge c18811aacbb4254e5) 12 :=
  by_window ([c7ce8775537a701c4, c8d20f34016151ff4] : List (Rule (edge c18811aacbb4254e5))).get 12 1 5 (by decide) (by decide)

noncomputable def c73c4eb9d3258732e : PortOrder.Rule (edge c5257700d7a24c0cf) :=
  PortOrder.labelled c5257700d7a24c0cf (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 13 0) (PortOrder.four 0 18 13 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c54423da265e3eada c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c54423da265e3eada c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c8c7fda72b092e791) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5257700d7a24c0cf.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c54423da265e3eada c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c71aab93458c7b880 : Rule (edge c51bb47bc1adbca12) :=
  labelled_rule c51bb47bc1adbca12 c80c23fcdda990f2c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @caf0cc8e0b90454d7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8c023cea81e09edb : Universal (edge ccc80e5f66e4de16b) 13 :=
  combine_pieces ccc80e5f66e4de16b c93b14bb413803bef c780957433c58d711 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 6 (by exact @ca8cc91cba6c44042) (by exact @cc342ca3d2da65c41) (by decide) (by decide)

def cc32b7af81c46a7c0 : Rule (edge c7679d6d837ea0dcb) :=
  labelled_rule c7679d6d837ea0dcb cd54c6dbfdebf63b3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @cec3ed15b36a5cf9f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce545535f1c021746 : Rule (edge c8c55c3c6667d93e5) :=
  labelled_rule c8c55c3c6667d93e5 c8974e957b1f102b9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 0 (by exact @c2f53c3349e9ba537) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c485461d5a0110037 : Universal (edge c7d95745049fb432f) 24 := by
  intro V _ R law room; exact single c72c0aa70e2e41748 R law (by change 24≤_; omega)

def cd84e75a081d08083 : Rule (edge c88d1e627b0761e2c) :=
  labelled_rule c88d1e627b0761e2c cbb467defd37c8a8b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c8ac7ccb33be1c5cc) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c758a396a28f5fe0d : Rule (edge c3dd3162e36d50b82) :=
  labelled_rule c3dd3162e36d50b82 cdec10b59f23c3b36 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c500611a77dbd1f9a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfc7e934a0eef5776 : Rule (edge cc3ee1309bf13cbd7) :=
  labelled_rule cc3ee1309bf13cbd7 c555b072b496aef5f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c08a769378c796971) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c14d212221b58cfd1 : Rule (edge ceedc148918a57de6) :=
  labelled_rule ceedc148918a57de6 cce6ec8e7333a28c6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c8d09ba2b2dcc2367) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf7946f4d3bdccbec : Rule (edge c7ba4c2aefef4e280) :=
  labelled_rule c7ba4c2aefef4e280 c19e7ba17e7ce8a8c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c4b23de2a73d2b5ca) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5fb687c3802a6954 : Rule (edge c7af033b912791a92) :=
  labelled_rule c7af033b912791a92 cd9f6f59090b8c7ef c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c5554888382e7ffa8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce180452a39360fe0 : Universal (edge c5b50567009aa4ee6) 12 :=
  LeafCertificates.relabel c5b50567009aa4ee6 c843e2178a7bbc7de ([0, 6, 7, 8, 9, 1, 2, 3, 4, 5, 10]).get false (by decide) (by decide) (by exact @ceebead7f13d30769) (by decide)

def c42a8807c5c53f792 : Rule (edge c264ef744595a70dc) :=
  labelled_rule c264ef744595a70dc c89ca70d91f36816c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c19a47f71a24c1ca7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce0c882adf957f1c3 : Universal (edge cafd9ada7b50ebc86) 11 :=
  LeafCertificates.relabel cafd9ada7b50ebc86 ced9016732b54980d ([7, 8, 0, 1, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c6b3d5ae4b80dd313) (by decide)

def c8cbe2a6be22758e6 : Rule (edge cda78a8d771f9d45b) :=
  labelled_rule cda78a8d771f9d45b cf4418266d429d7de c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c8951dff0d3182907) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c35c2f9309ab961ce : Rule (edge c48ccc793befd152b) :=
  labelled_rule c48ccc793befd152b cc13cd1b62416b086 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @cc827a5a30d607dbb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc0eb1ec4e20dc3f2 : Rule (edge c0e6cf8882cb8e88e) :=
  labelled_rule c0e6cf8882cb8e88e ca595167e99172dd3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c3884e070508c2d79) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbcfd4a6475dc437e : Rule (edge c2c0ce567d51175a5) :=
  labelled_rule c2c0ce567d51175a5 ca223d1850473172f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c1a16132df17e9d49) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb48ffa8eab8c66fe : Rule (edge c6b9400dfe3b914ea) :=
  labelled_rule c6b9400dfe3b914ea c4038fb9b25c265fd cc3ffb705c68eb4eb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c2ab59dd19dccb297) (by decide) (by decide)

theorem ccededbafcdb2d428 : Universal (edge c7a6ae69638d2fc56) 14 :=
  by_window ([cf69a656be91ce95a, c3741ffbd73312b2a] : List (Rule (edge c7a6ae69638d2fc56))).get 14 4 3 (by decide) (by decide)

def caaeb0a7e55ca82ff : Rule (edge c75898b0bdc017ed6) :=
  labelled_rule c75898b0bdc017ed6 c0857a6e019e86e30 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cf05c65473d5b2ca8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca87b02e6773ca17b : Rule (edge cde154ec02cc184e9) :=
  labelled_rule cde154ec02cc184e9 c23c160a343dda29e cc3ffb705c68eb4eb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c2ab59dd19dccb297) (by decide) (by decide)

theorem c6307ffe3b0a8a31e : Universal (edge c0a5632c1312041fb) 16 :=
  by_window ([c4d112d5349a8b176, cbe395dad52bc7ee3] : List (Rule (edge c0a5632c1312041fb))).get 16 5 3 (by decide) (by decide)

def c9e55ac8c815a2388 : Rule (edge cc9815b31d8ea0411) :=
  labelled_rule cc9815b31d8ea0411 c7d359e1e5f8adb6e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @c148bdbf3f071fb57) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c66204c9eeffb8f51 : Universal (edge cdff7071f647c71e2) 18 :=
  combine_pieces cdff7071f647c71e2 c93b14bb413803bef c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 11 (by exact @ca8cc91cba6c44042) (by exact @c189a949350befae5) (by decide) (by decide)

def cca6e7fe1332fa092 : Rule (edge c3ad34836abac26db) :=
  labelled_rule c3ad34836abac26db c333a878e83ea8d96 c2c4e8172f1c0c31e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @caad2e62727bf0e02) (by decide) (by decide)

def cab986967139e9e31 : Rule (edge cbbc1216a540f49fd) :=
  labelled_rule cbbc1216a540f49fd c318e866e782d32cc c2c4e8172f1c0c31e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 9 (by exact @cdc2b1b079392c4a9) (by exact @caad2e62727bf0e02) (by decide) (by decide)

def c6d568c1dccdac31f : Rule (edge c149d5fdc1702e371) :=
  labelled_rule c149d5fdc1702e371 c4781a4657d72e7b6 c2c4e8172f1c0c31e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inr (.inl 7), .inr (.inl 8)]).get
    1 9 (by exact @cd06fbaed28e3fe49) (by exact @caad2e62727bf0e02) (by decide) (by decide)

theorem cce2cc9945c5d9865 : Universal (edge cfb0604fbb5a9f63f) 10 :=
  by_window ([c90d2f216a971c789, ccf46dfb5ed79d478] : List (Rule (edge cfb0604fbb5a9f63f))).get 10 5 0 (by decide) (by decide)

def c75c67999cc4f6267 : Rule (edge c887a61ff125d5d62) :=
  labelled_rule c887a61ff125d5d62 c506505ea77394bb5 cf12c4754a7b954f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @ccb7cf56496c3cafe) (by decide) (by decide)

theorem cb836f5ea6e15d6a4 : Universal (edge c52792b57f35a8a10) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c52792b57f35a8a10))).get ([c7b2d554aa280490f] : List (PortOrder.Rule (edge c52792b57f35a8a10))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def c27a64c046cc886eb : PortOrder.Rule (edge c8fae1a8704e583b8) :=
  PortOrder.labelled c8fae1a8704e583b8 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c13819a047b221c28 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c13819a047b221c28 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @ca5ecd6471b12721d) (by exact @c7227043c9b76d235))
    cdd917950efc0aa13 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8fae1a8704e583b8.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c13819a047b221c28 c506505ea77394bb5) p)) (cdd917950efc0aa13 e.1) (cdd917950efc0aa13 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cd88851eb9fa97302 : PortOrder.Rule (edge cae69a0da664992af) :=
  PortOrder.labelled cae69a0da664992af (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c86c3bfcde81ea5ff c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c86c3bfcde81ea5ff c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @cfddf5f682f020ba1) (by exact @c7227043c9b76d235))
    ccda772dd62225f9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cae69a0da664992af.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c86c3bfcde81ea5ff c506505ea77394bb5) p)) (ccda772dd62225f9d e.1) (ccda772dd62225f9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cab172b608d0ed9d0 : PortOrder.Rule (edge c70a0600ffe141c10) :=
  PortOrder.labelled c70a0600ffe141c10 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 cc7f07ccc878a7ebe c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 cc7f07ccc878a7ebe c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c467d53fc082273ea) (by exact @c7227043c9b76d235))
    c43de6656a5511836 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c70a0600ffe141c10.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 cc7f07ccc878a7ebe c506505ea77394bb5) p)) (c43de6656a5511836 e.1) (c43de6656a5511836 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c789088ffbe2b9f3c : PortOrder.Rule (edge c95071e90d24532f4) :=
  PortOrder.labelled c95071e90d24532f4 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 cf3145ac20698ecf3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 cf3145ac20698ecf3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c101b4cbd28b80562) (by exact @c7227043c9b76d235))
    c6d5268528d80d953 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95071e90d24532f4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 cf3145ac20698ecf3 c506505ea77394bb5) p)) (c6d5268528d80d953 e.1) (c6d5268528d80d953 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca68da7b08c81529f : PortOrder.Rule (edge c7e78d8bbb82775c6) :=
  PortOrder.labelled c7e78d8bbb82775c6 (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 cdc667e37743f009c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 cdc667e37743f009c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c3dba2d2faa9c986f) (by exact @c7227043c9b76d235))
    cf3bb562c7fe05b2d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7e78d8bbb82775c6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 cdc667e37743f009c c506505ea77394bb5) p)) (cf3bb562c7fe05b2d e.1) (cf3bb562c7fe05b2d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c3aba11f8468d64e9 : Rule (edge cbb13e71984c7669d) :=
  labelled_rule cbb13e71984c7669d c506505ea77394bb5 c9a3e18b897c57fc3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ca29329e6f78ec9de) (by decide) (by decide)

theorem c6b6dc9d16e009114 : Universal (edge caee1f6fa9f11d051) 17 :=
  combine_pieces caee1f6fa9f11d051 cbfa326a20acdc113 c95a32a9694627dfb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @c880defba1914d60c) (by exact @cac0b54d3f20160f2) (by decide) (by decide)

theorem c54aba97c5d0ab118 : Universal (edge c84d5078053e88357) 18 :=
  combine_pieces c84d5078053e88357 cbfa326a20acdc113 c16b7c4dac961a95b ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @c880defba1914d60c) (by exact @c5dae3387ad8c0244) (by decide) (by decide)

def c1b6c3f1997a6439c : Rule (edge cde7ac3fa551b0aba) :=
  labelled_rule cde7ac3fa551b0aba c506505ea77394bb5 c033f7108dab239b7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cbf0e37adfb4fcdb2) (by decide) (by decide)

def c185dd83e6cdee39a : Rule (edge c5a1bdab3c000badf) :=
  labelled_rule c5a1bdab3c000badf c0ff8ffbe6dd9b5b7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c66bffd91e910c67e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7075ef539fa10514 : Rule (edge c19ec61e856fa8bab) :=
  labelled_rule c19ec61e856fa8bab c506505ea77394bb5 c147edd36d910d09d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c0310d4341233cfa2) (by decide) (by decide)

def c3cc007db780e4365 : Rule (edge c47d7fbb75a0e591c) :=
  labelled_rule c47d7fbb75a0e591c c09b97b6593abec71 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cbadef663d57155d6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf50760b63a5b2892 : Rule (edge ceac1c9e58f0c4147) :=
  labelled_rule ceac1c9e58f0c4147 c506505ea77394bb5 c4b6c4d990c2d1799 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c5ff3b5ac48af2fea) (by decide) (by decide)

def c4fbf58992d1825c3 : Rule (edge cc70ac2acc2ec1144) :=
  labelled_rule cc70ac2acc2ec1144 c506505ea77394bb5 cdb9cc232a856da6e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cb43e51dcf9c85564) (by decide) (by decide)

theorem ce4b4e36e7904be0e : Universal (edge c79b94cfa27e67760) 18 :=
  combine_pieces c79b94cfa27e67760 cbfa326a20acdc113 c245dec2225de79ea ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 13 (by exact @c880defba1914d60c) (by exact @c0997886808ad09a6) (by decide) (by decide)

def cae0e69330f3a9108 : Rule (edge c5ec20cd77f955ddf) :=
  labelled_rule c5ec20cd77f955ddf c8de79d9e54c381ba c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c3d1cfb662f77f3d7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9da67856573dc7df : Rule (edge c8aa7bb7a7e88e0b6) :=
  labelled_rule c8aa7bb7a7e88e0b6 c506505ea77394bb5 ca1a571184679581a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c84f1b17320c004e1) (by decide) (by decide)

def cf52bdacaa2c81acb : Rule (edge c8cd944132c1627ab) :=
  labelled_rule c8cd944132c1627ab c03ad17a95948fc10 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c66589bf66f2c0849) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc4e79f463d0c0862 : Rule (edge c32d1a67cdb1dc0de) :=
  labelled_rule c32d1a67cdb1dc0de c506505ea77394bb5 c1aa0eeaf19b4a1e3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c0e6785cf748d18e9) (by decide) (by decide)

def cdc8579eceaa4c44f : Rule (edge c93343de9d1a4289a) :=
  labelled_rule c93343de9d1a4289a c8fc51f7eb37c7936 c50985c34be40fda7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 12 (by exact @c9a42a21c55c730d0) (by exact @ced93a181d1ed3dc3) (by decide) (by decide)

theorem cbfa9ab530b44a3a1 : Universal (edge cdf490323a0e1e5cb) 19 :=
  combine_pieces cdf490323a0e1e5cb c93b14bb413803bef cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @ca8cc91cba6c44042) (by exact @c2285942f081c846a) (by decide) (by decide)

theorem caa3b416e2b0092e7 : Universal (edge c2abd7ed6e9c10939) 10 :=
  LeafCertificates.relabel c2abd7ed6e9c10939 ce47ecd68a1f8390c ([1, 0, 3, 4, 5, 6, 2, 7, 8]).get true (by decide) (by decide) (by exact @c5445c62b48a290f3) (by decide)

def cfdab8ac08843ec82 : Rule (edge c8e57e401bad156fd) :=
  labelled_rule c8e57e401bad156fd c506505ea77394bb5 ceca12a26d4aa77ea ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cdc5739d57b532ba4) (by decide) (by decide)

def ca96c75bed172df68 : Rule (edge ce444709b7c3e3314) :=
  labelled_rule ce444709b7c3e3314 c506505ea77394bb5 cdd84dd692affdab1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c2ecb2d5c599800f0) (by decide) (by decide)

theorem c7a537c25d9cfbdcb : Universal (edge c8fd662a5c1127248) 20 :=
  combine_pieces c8fd662a5c1127248 c5920c1f4104867f2 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c7bcb334011092782) (by exact @c2285942f081c846a) (by decide) (by decide)

def c104ea54a6ee6a15f : Rule (edge ca49ed4195f423b48) :=
  labelled_rule ca49ed4195f423b48 c506505ea77394bb5 ca6299d68e0551478 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c484b8b5a1f0eb59f) (by decide) (by decide)

theorem cab361c3022b57902 : Universal (edge c276f5aecc933e5b7) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c276f5aecc933e5b7))).get ([cf43c4d6e6f974cd3] : List (PortOrder.Rule (edge c276f5aecc933e5b7))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def cc90e4b797e27896c : PortOrder.Rule (edge cba7570fd63d97d81) :=
  PortOrder.labelled cba7570fd63d97d81 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 12 0) (PortOrder.four 0 14 12 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c13819a047b221c28 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c13819a047b221c28 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @ca5ecd6471b12721d) (by exact @c7227043c9b76d235))
    cdd917950efc0aa13 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cba7570fd63d97d81.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c13819a047b221c28 c506505ea77394bb5) p)) (cdd917950efc0aa13 e.1) (cdd917950efc0aa13 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cf78ccb8754a7cbd7 : PortOrder.Rule (edge cdb49f1b8db16c5fa) :=
  PortOrder.labelled cdb49f1b8db16c5fa (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c86c3bfcde81ea5ff c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c86c3bfcde81ea5ff c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @cfddf5f682f020ba1) (by exact @c7227043c9b76d235))
    ccda772dd62225f9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdb49f1b8db16c5fa.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c86c3bfcde81ea5ff c506505ea77394bb5) p)) (ccda772dd62225f9d e.1) (ccda772dd62225f9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8c315e81291fc86f : PortOrder.Rule (edge cd9b06b0ae0c77e9f) :=
  PortOrder.labelled cd9b06b0ae0c77e9f (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cc7f07ccc878a7ebe c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 cc7f07ccc878a7ebe c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @c467d53fc082273ea) (by exact @c7227043c9b76d235))
    c43de6656a5511836 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd9b06b0ae0c77e9f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cc7f07ccc878a7ebe c506505ea77394bb5) p)) (c43de6656a5511836 e.1) (c43de6656a5511836 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ca4a7a3a056455039 : PortOrder.Rule (edge ce489a9509e2157b7) :=
  PortOrder.labelled ce489a9509e2157b7 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 17 15 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cf3145ac20698ecf3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 cf3145ac20698ecf3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @c101b4cbd28b80562) (by exact @c7227043c9b76d235))
    c6d5268528d80d953 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce489a9509e2157b7.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cf3145ac20698ecf3 c506505ea77394bb5) p)) (c6d5268528d80d953 e.1) (c6d5268528d80d953 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c1cb27341cebb9ea9 : Rule (edge cb37b3b37ec8271bf) :=
  labelled_rule cb37b3b37ec8271bf c506505ea77394bb5 c942f84149266465c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ce26b9500276e65c4) (by decide) (by decide)

def c6660b7b4b2a2bf54 : Rule (edge cb37b3b37ec8271bf) :=
  labelled_rule cb37b3b37ec8271bf c27f2b9c27e227d89 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9]).get
    10 0 (by exact @cd531c4c4d397f444) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c03d450bccd71e8af : Universal (edge c6468b773a665e5e1) 12 :=
  LeafCertificates.relabel c6468b773a665e5e1 c95a32a9694627dfb ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cac0b54d3f20160f2) (by decide)

def ca982b9cc28856788 : Rule (edge cc1281ab4dce7335b) :=
  labelled_rule cc1281ab4dce7335b c66b70e17d2f79cdf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ccdc01fa4854d84ba) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c53b44a449796336f : Rule (edge c178e71ce8e22c7c4) :=
  labelled_rule c178e71ce8e22c7c4 c78177deb6c7f7c53 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c38a2915569e1ddf9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5849ae7ffe0c6810 : Rule (edge c73b27422acd842cb) :=
  labelled_rule c73b27422acd842cb cb03aa83801336a73 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @ce0c23959ec2114cb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c58d1c6be3768b56d : Rule (edge c29edca31e17ffc2e) :=
  labelled_rule c29edca31e17ffc2e c284f9e773fc3e78e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c8bb33120c5d79e30) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1db7bca6089f4eee : Rule (edge c7f68ed8236f56581) :=
  labelled_rule c7f68ed8236f56581 cb601980fa515bd56 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ca959fd6d9255e030) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6a6c586b1f2ae00e : Rule (edge cddd47468db4c3b6b) :=
  labelled_rule cddd47468db4c3b6b cc798c3db1c05232d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c894973ffb0d7bddb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c830fe4b4d7afdee6 : Rule (edge c667368ed80aa54a2) :=
  labelled_rule c667368ed80aa54a2 c610b7f39ce6e06a1 ccd37b1464522af8c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 11 (by exact @c3ce7e2d578d5b7e1) (by exact @cabc8aae16e8bb00b) (by decide) (by decide)

theorem c57e6dd7ae91d5a7b : Universal (edge c75c630e5beeffaf3) 19 :=
  combine_pieces c75c630e5beeffaf3 c93b14bb413803bef ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @ca8cc91cba6c44042) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

def c106e41958d9aa0da : Rule (edge c7774c108142d08fe) :=
  labelled_rule c7774c108142d08fe c506505ea77394bb5 cc40f39e42ac7af22 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cda72f7547ce9f6e2) (by decide) (by decide)

def ccb57d4e93de157c9 : Rule (edge c57e9534d0e332c0e) :=
  labelled_rule c57e9534d0e332c0e cda7f96467e305c3f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    12 0 (by exact @cd97bf691088489f3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def caed4cb5c22ccc538 : Rule (edge c037fbe53c22ea4e0) :=
  labelled_rule c037fbe53c22ea4e0 c506505ea77394bb5 cbd55ef5634f78c8d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c23b8c1b1f88d9080) (by decide) (by decide)

def c6123eba9ca3c61bd : Rule (edge cce8b9326f73ebb54) :=
  labelled_rule cce8b9326f73ebb54 c831777c3b08a98e4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c501a824380214b51) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb47f8f3bd5a7cd9b : Rule (edge c5899820cb5795b50) :=
  labelled_rule c5899820cb5795b50 c506505ea77394bb5 caea2234528555f82 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c82c40d3e1b197335) (by decide) (by decide)

def c32e6d5a2adc8ab25 : Rule (edge c7d5e995fb98292e8) :=
  labelled_rule c7d5e995fb98292e8 c506505ea77394bb5 c78388cc03dc6a7f6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @caff4fd9e66167c0a) (by decide) (by decide)

noncomputable def c4870f1d67827af20 : PortOrder.Rule (edge c3fe2389354a2501e) :=
  PortOrder.labelled c3fe2389354a2501e (PortOrder.four 4 0 10 0) (PortOrder.four 4 0 12 0) (PortOrder.four 14 0 12 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @ca5ecd6471b12721d) (by exact @c7227043c9b76d235))
    c70c3f9ca50361794 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3fe2389354a2501e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c13819a047b221c28 c506505ea77394bb5) p)) (c70c3f9ca50361794 e.1) (c70c3f9ca50361794 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c945012ed575ff748 : Rule (edge c12c3c2f80be300e2) :=
  labelled_rule c12c3c2f80be300e2 c506505ea77394bb5 cc2f7c8bd99c9a25c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cbb9acf8c099a4cf8) (by decide) (by decide)

def cc85930f02c491671 : Rule (edge cafe2efcef4547cd6) :=
  labelled_rule cafe2efcef4547cd6 c506505ea77394bb5 c27f2b9c27e227d89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cd531c4c4d397f444) (by decide) (by decide)

theorem c5f89ef65dd90426c : Universal (edge c9a5b65799ab032b7) 17 :=
  combine_pieces c9a5b65799ab032b7 c4319013caf46d86a c95a32a9694627dfb ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    8 12 (by exact @cf17b60b9293016ec) (by exact @cac0b54d3f20160f2) (by decide) (by decide)

def c4a2bcdb5c5c142fd : Rule (edge cec7f2e58bbe3597c) :=
  labelled_rule cec7f2e58bbe3597c c506505ea77394bb5 c6f4075036e3ae25a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc06af49271e7a35c) (by decide) (by decide)

noncomputable def cfb4a897d4f653cc8 : PortOrder.Rule (edge cc35cfd44b9040b1e) :=
  PortOrder.labelled cc35cfd44b9040b1e (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @c5dae3387ad8c0244) (by exact @c7227043c9b76d235))
    cf0cb4130bb058e1f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cc35cfd44b9040b1e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c16b7c4dac961a95b c506505ea77394bb5) p)) (cf0cb4130bb058e1f e.1) (cf0cb4130bb058e1f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c25bed5f472ed3249 : PortOrder.Rule (edge c0658b5627471f947) :=
  PortOrder.labelled c0658b5627471f947 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c3dac5a5f1977a535 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c3dac5a5f1977a535 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @ccaf1a554678f42e4) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0658b5627471f947.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c3dac5a5f1977a535 c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c8d8e4134fdf99830 : PortOrder.Rule (edge c0791b272b8afeed3) :=
  PortOrder.labelled c0791b272b8afeed3 (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c60697ac9b34e62af c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c60697ac9b34e62af c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c8484983ebfb6ea22) (by exact @c7227043c9b76d235))
    cece2178da125477a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0791b272b8afeed3.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c60697ac9b34e62af c506505ea77394bb5) p)) (cece2178da125477a e.1) (cece2178da125477a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c0f21754e977947cd : Rule (edge cc474fad04253c4fe) :=
  labelled_rule cc474fad04253c4fe c333a878e83ea8d96 cbd55ef5634f78c8d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7)]).get
    3 8 (by exact @c23283b870e88006f) (by exact @c23b8c1b1f88d9080) (by decide) (by decide)

noncomputable def ceeee18ce2313f9da : PortOrder.Rule (edge c95da19c4fa4ccf22) :=
  PortOrder.labelled c95da19c4fa4ccf22 (PortOrder.four 4 0 11 0) (PortOrder.four 4 0 13 0) (PortOrder.four 15 0 13 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @c0997886808ad09a6) (by exact @c7227043c9b76d235))
    cf0cb4130bb058e1f (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c95da19c4fa4ccf22.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c245dec2225de79ea c506505ea77394bb5) p)) (cf0cb4130bb058e1f e.1) (cf0cb4130bb058e1f e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c915da7d342100698 : PortOrder.Rule (edge ce5142f439398e627) :=
  PortOrder.labelled ce5142f439398e627 (PortOrder.four 0 4 12 0) (PortOrder.four 0 6 15 0) (PortOrder.four 0 18 15 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca98f18e0a2045cab c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 ca98f18e0a2045cab c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @ccc2efcbeaed37d93) (by exact @c7227043c9b76d235))
    cbe18630cd611530a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce5142f439398e627.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 ca98f18e0a2045cab c506505ea77394bb5) p)) (cbe18630cd611530a e.1) (cbe18630cd611530a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c84b4c49a78ff6fca : PortOrder.Rule (edge c02c67f28eb51499f) :=
  PortOrder.labelled c02c67f28eb51499f (PortOrder.four 0 4 13 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 19 16 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c7ccfc372dfa7cd49 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c7ccfc372dfa7cd49 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c863056399786b84b) (by exact @c7227043c9b76d235))
    cece2178da125477a (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c02c67f28eb51499f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c7ccfc372dfa7cd49 c506505ea77394bb5) p)) (cece2178da125477a e.1) (cece2178da125477a e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c763d11eae193e62f : Universal (edge c5a3499e888d95d33) 15 :=
  combine_pieces c5a3499e888d95d33 c93b14bb413803bef c4319013caf46d86a ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 8 (by exact @ca8cc91cba6c44042) (by exact @cf17b60b9293016ec) (by decide) (by decide)

theorem c23a0c2ad1adc3052 : Universal (edge c8e5cb27eda418e17) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8e5cb27eda418e17))).get ([c40832db0e7b62e99] : List (PortOrder.Rule (edge c8e5cb27eda418e17))).get 22 11 (by decide) (by decide) (by decide)

theorem cfb85e23e5d7196b4 : Universal (edge c7c30dc279ff1c30f) 24 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7c30dc279ff1c30f))).get ([c7b0ac3d73b356712] : List (PortOrder.Rule (edge c7c30dc279ff1c30f))).get 24 12 (by decide) (by decide) (by decide)

theorem cb0c75e410a9bdb1b : Universal (edge c9a3bde893cea0dcb) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9a3bde893cea0dcb))).get ([c1bc33c354c9899fc] : List (PortOrder.Rule (edge c9a3bde893cea0dcb))).get 26 13 (by decide) (by decide) (by decide)

theorem c18eba14785ce0541 : Universal (edge c85eb8ede4142f45a) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c85eb8ede4142f45a))).get ([ca9a8d0992cd63fac] : List (PortOrder.Rule (edge c85eb8ede4142f45a))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def c75cb9fa617004257 : PortOrder.Rule (edge ca9719927765a0d84) :=
  PortOrder.labelled ca9719927765a0d84 (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c892aad55cfb8d8f5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c892aad55cfb8d8f5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @cd907f8cf7348ad26) (by exact @c7227043c9b76d235))
    cdd917950efc0aa13 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca9719927765a0d84.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c892aad55cfb8d8f5 c506505ea77394bb5) p)) (cdd917950efc0aa13 e.1) (cdd917950efc0aa13 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c3ccfa8990ad480f7 : PortOrder.Rule (edge ce8fce7766d129986) :=
  PortOrder.labelled ce8fce7766d129986 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c01e2bb6afdafa860 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c01e2bb6afdafa860 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @cfa7b51deb05d1888) (by exact @c7227043c9b76d235))
    ccda772dd62225f9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce8fce7766d129986.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c01e2bb6afdafa860 c506505ea77394bb5) p)) (ccda772dd62225f9d e.1) (ccda772dd62225f9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c872874b45c9a66d2 : PortOrder.Rule (edge cffacfdd805601b8e) :=
  PortOrder.labelled cffacfdd805601b8e (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 cca2cea911a692483 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 cca2cea911a692483 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @cda260e26b445a57d) (by exact @c7227043c9b76d235))
    c43de6656a5511836 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cffacfdd805601b8e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 cca2cea911a692483 c506505ea77394bb5) p)) (c43de6656a5511836 e.1) (c43de6656a5511836 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c11ac85749479415f : PortOrder.Rule (edge c1565b4c4e7f97d9b) :=
  PortOrder.labelled c1565b4c4e7f97d9b (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 ca94c53015539b57a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 ca94c53015539b57a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @c4fda4138b6609e31) (by exact @c7227043c9b76d235))
    c6d5268528d80d953 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c1565b4c4e7f97d9b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 ca94c53015539b57a c506505ea77394bb5) p)) (c6d5268528d80d953 e.1) (c6d5268528d80d953 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c401de1c9f76e67b8 : PortOrder.Rule (edge ca2ffe1be8f766a2d) :=
  PortOrder.labelled ca2ffe1be8f766a2d (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 18 17 0)
    (PortOrder.forests c506505ea77394bb5 cb818350f12872577 c8c0077b631891479 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cb818350f12872577 c8c0077b631891479 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cd8753a6bb94e4d3c) (by exact @ce73b1d82cc4d8fb8) (by exact @c7227043c9b76d235))
    cf3bb562c7fe05b2d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca2ffe1be8f766a2d.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cb818350f12872577 c8c0077b631891479 c506505ea77394bb5) p)) (cf3bb562c7fe05b2d e.1) (cf3bb562c7fe05b2d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def cdd3836ee32325d73 : Rule (edge c91b367358a3b80f4) :=
  labelled_rule c91b367358a3b80f4 c506505ea77394bb5 c7ffceac483649928 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c815e48245ba417eb) (by decide) (by decide)

theorem c2a2117d2c49e89a4 : Universal (edge c23072a98f7a3a089) 10 :=
  LeafCertificates.relabel c23072a98f7a3a089 c6f4075036e3ae25a ([0, 1, 3, 2, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @cc06af49271e7a35c) (by decide)

theorem caa01a22a185e780e : Universal (edge c165ca3705f8644af) 19 :=
  combine_pieces c165ca3705f8644af c34528b204d6d708e cf26518c3639bd1ce ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 14 (by exact @ccd00be39ba661236) (by exact @cd0f3440488df2ae7) (by decide) (by decide)

def cfbdcabb10e14ab46 : Rule (edge c07d00477c1a7133f) :=
  labelled_rule c07d00477c1a7133f c506505ea77394bb5 cf16ece07f7cacdc1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c99073c86a30f5a7c) (by decide) (by decide)

def c4ec3a141a79512af : Rule (edge c5ea27d485351941d) :=
  labelled_rule c5ea27d485351941d c07b289805597278a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c9313cff810de0bf8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3c1c61debcaca979 : Rule (edge cbc02c441613ab9bc) :=
  labelled_rule cbc02c441613ab9bc c506505ea77394bb5 c4ac46f07d58bc1a2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c4e63e7532d3a140a) (by decide) (by decide)

def c3890c356372488a8 : Rule (edge c4ebc20a1bb261d4b) :=
  labelled_rule c4ebc20a1bb261d4b cd638038916337ddd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @ca8a7d8169f793f12) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c857cc44644087d2d : Rule (edge c231a4d766aae8533) :=
  labelled_rule c231a4d766aae8533 c506505ea77394bb5 cfa4e28513cbe4b43 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c568a7a5486de2f09) (by decide) (by decide)

def cd3287bf5f9e2cfc4 : Rule (edge c268229b1102453a8) :=
  labelled_rule c268229b1102453a8 cc41115d31640a09c cefa23799c5e63e48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @c0c476df98893d82f) (by decide) (by decide)

def ce380b57252cfd809 : Rule (edge cabbaf58c32b4d76e) :=
  labelled_rule cabbaf58c32b4d76e c506505ea77394bb5 c5c213f3e7246ff68 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c91aedb54dfb2e700) (by decide) (by decide)

theorem c2a184d9cc095c057 : Universal (edge cf0f933437a962535) 19 :=
  combine_pieces cf0f933437a962535 c34528b204d6d708e c9da46aed31acacb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 14 (by exact @ccd00be39ba661236) (by exact @cb6e7b973e3c01b05) (by decide) (by decide)

def c041c5e78ea4f94d8 : Rule (edge c40a1b94981414648) :=
  labelled_rule c40a1b94981414648 c7110bc4bfcdd4b92 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @ceb36ca9eff500cca) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8beb98cc8009f280 : Rule (edge cafaecc383201d927) :=
  labelled_rule cafaecc383201d927 c506505ea77394bb5 c5add4d7cf61164f5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cb7fec98db3983a67) (by decide) (by decide)

def c67c9c2db5bb284fe : Rule (edge c8c4a288427b56956) :=
  labelled_rule c8c4a288427b56956 cac50cf33320e3ca5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c5fb1e579ac9f080c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c356f24093326a1af : Rule (edge c4b9640dc9fe1193a) :=
  labelled_rule c4b9640dc9fe1193a c506505ea77394bb5 c73a261effe60764e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cac993d57d2e571a0) (by decide) (by decide)

def ce6169ea3517a22bf : Rule (edge c4b9640dc9fe1193a) :=
  labelled_rule c4b9640dc9fe1193a c23c160a343dda29e c50985c34be40fda7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @ced93a181d1ed3dc3) (by decide) (by decide)

def c8b2cee6854e27d89 : Rule (edge c0e01746bd7359f62) :=
  labelled_rule c0e01746bd7359f62 c610b7f39ce6e06a1 c50985c34be40fda7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @ced93a181d1ed3dc3) (by decide) (by decide)

def c03b40d2e080d9cd9 : Rule (edge cf4461e82c1791da7) :=
  labelled_rule cf4461e82c1791da7 c506505ea77394bb5 cb6bffbdd9d18e521 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cf9d4c8939fa743cd) (by decide) (by decide)

def cf9fb05d4c0a3e97c : Rule (edge cf4461e82c1791da7) :=
  labelled_rule cf4461e82c1791da7 c4038fb9b25c265fd cbfdfe6567bcc7318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c6dc29d6fe8398ab2) (by decide) (by decide)

def c83130d46f5389c3c : Rule (edge c3f0ef14818b3e1b9) :=
  labelled_rule c3f0ef14818b3e1b9 c23c160a343dda29e cbfdfe6567bcc7318 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c6dc29d6fe8398ab2) (by decide) (by decide)

def c6f394392824432f0 : Rule (edge ceca171e62d288079) :=
  labelled_rule ceca171e62d288079 c333a878e83ea8d96 c99997938bcb6729c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cd9fa4fb5ab64a335) (by decide) (by decide)

theorem cb6ab2b2e16db4b9f : Universal (edge cc4ad592b83dc5504) 22 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc4ad592b83dc5504))).get ([c6dfc63127f0784c3] : List (PortOrder.Rule (edge cc4ad592b83dc5504))).get 22 11 (by decide) (by decide) (by decide)

theorem c49d383ece40e3d48 : Universal (edge cb0d3b64c55de7f69) 12 :=
  LeafCertificates.relabel cb0d3b64c55de7f69 cda7f96467e305c3f ([0, 9, 8, 7, 6, 10, 4, 3, 2, 1, 5, 11]).get false (by decide) (by decide) (by exact @cd97bf691088489f3) (by decide)

theorem c0a6597a41e53f736 : Universal (edge c126a45bb7f14bc6e) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge c126a45bb7f14bc6e))).get ([ca379b356089d22b4] : List (PortOrder.Rule (edge c126a45bb7f14bc6e))).get 26 13 (by decide) (by decide) (by decide)

theorem c81ddc97b0ea7aba4 : Universal (edge c0d75d358b4f40f14) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0d75d358b4f40f14))).get ([cf0f69798e30a483a] : List (PortOrder.Rule (edge c0d75d358b4f40f14))).get 28 14 (by decide) (by decide) (by decide)

noncomputable def ce24841d36d27e8b5 : PortOrder.Rule (edge c0cbf37bb8105160c) :=
  PortOrder.labelled c0cbf37bb8105160c (PortOrder.four 0 4 10 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c892aad55cfb8d8f5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c892aad55cfb8d8f5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @cd907f8cf7348ad26) (by exact @c7227043c9b76d235))
    cdd917950efc0aa13 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0cbf37bb8105160c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c892aad55cfb8d8f5 c506505ea77394bb5) p)) (cdd917950efc0aa13 e.1) (cdd917950efc0aa13 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c043b0fb4f630eb8a : PortOrder.Rule (edge ce201113a58904391) :=
  PortOrder.labelled ce201113a58904391 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c01e2bb6afdafa860 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 c01e2bb6afdafa860 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @cfa7b51deb05d1888) (by exact @c7227043c9b76d235))
    ccda772dd62225f9d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce201113a58904391.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 c01e2bb6afdafa860 c506505ea77394bb5) p)) (ccda772dd62225f9d e.1) (ccda772dd62225f9d e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c5ac6ada928a60f89 : PortOrder.Rule (edge c092756cbcc86a6ba) :=
  PortOrder.labelled c092756cbcc86a6ba (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 15 0) (PortOrder.four 0 16 15 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cca2cea911a692483 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 cca2cea911a692483 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @cda260e26b445a57d) (by exact @c7227043c9b76d235))
    c43de6656a5511836 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c092756cbcc86a6ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 cca2cea911a692483 c506505ea77394bb5) p)) (c43de6656a5511836 e.1) (c43de6656a5511836 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c07bd7bba65ca25d0 : PortOrder.Rule (edge c9ffe3fc1c6cdd5e5) :=
  PortOrder.labelled c9ffe3fc1c6cdd5e5 (PortOrder.four 0 4 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 ca94c53015539b57a c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c147beb9bb9d8fad7 ca94c53015539b57a c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c2e762c9b13208d3d) (by exact @c4fda4138b6609e31) (by exact @c7227043c9b76d235))
    c6d5268528d80d953 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9ffe3fc1c6cdd5e5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c147beb9bb9d8fad7 ca94c53015539b57a c506505ea77394bb5) p)) (c6d5268528d80d953 e.1) (c6d5268528d80d953 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c093b00696bde8e2b : Rule (edge c7e393f31fca1f38e) :=
  labelled_rule c7e393f31fca1f38e c506505ea77394bb5 c4097e6f113926cbb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cfd814451cbd35884) (by decide) (by decide)

def c2fddc992c070c41f : Rule (edge c7e393f31fca1f38e) :=
  labelled_rule c7e393f31fca1f38e c57cc2276582ae1d4 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @c9fba0585673821ac) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6d93f17b21d95929 : Rule (edge c552f12ec5fb9408e) :=
  labelled_rule c552f12ec5fb9408e c506505ea77394bb5 c0ad30391f10776ba ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cc5eac36468174fe4) (by decide) (by decide)

theorem c96e839ff944710f1 : Universal (edge c04fdfe0d8ba1e14e) 13 :=
  LeafCertificates.relabel c04fdfe0d8ba1e14e c16b7c4dac961a95b ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c5dae3387ad8c0244) (by decide)

def ccd583e2d7d09ba07 : Rule (edge c3e8bdbe7bf240bbe) :=
  labelled_rule c3e8bdbe7bf240bbe c506505ea77394bb5 c12f019cdbf4c14e2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf944f177c62b30ba) (by decide) (by decide)

def cdea9560f80fffcc3 : Rule (edge c4793e191b54b1fbd) :=
  labelled_rule c4793e191b54b1fbd cf68f7a128d28a37a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c26d373fd37d1ff4c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9ebb3064a964a88d : Rule (edge c6beceded906bf7e8) :=
  labelled_rule c6beceded906bf7e8 c506505ea77394bb5 c18cd7645a3bc0f8b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c6f2bcc9fa0fc9383) (by decide) (by decide)

def c5586dfb5ffe4bae1 : Rule (edge ccaf4843d8cecaca7) :=
  labelled_rule ccaf4843d8cecaca7 c8fae26dcea24dc39 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @ce1b74a97c3b5b5e6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c384b47375b089096 : Rule (edge c0c8e3f34e95c0edc) :=
  labelled_rule c0c8e3f34e95c0edc c506505ea77394bb5 c5146a072ff53bfcc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c5bd99587f3e7f198) (by decide) (by decide)

theorem c700c12c42c5dd3c0 : Universal (edge ccb634812ca521a3a) 13 :=
  LeafCertificates.relabel ccb634812ca521a3a c245dec2225de79ea ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]).get false (by decide) (by decide) (by exact @c0997886808ad09a6) (by decide)

def ce07e4c9cedb8ca0a : Rule (edge c53b4300778f31b6a) :=
  labelled_rule c53b4300778f31b6a c506505ea77394bb5 cbabb26eb14f8600c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf1a998cb83764d7f) (by decide) (by decide)

def c8584f5173fed746e : Rule (edge cff1bf9da3d511108) :=
  labelled_rule cff1bf9da3d511108 cd704c9696bcf6e17 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c1ac84a7b1c7eb348) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7f938678cc500780 : Rule (edge c1c8bbaa1fe7b7347) :=
  labelled_rule c1c8bbaa1fe7b7347 c506505ea77394bb5 ca15bb3705052a85a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c2d99a15e25093372) (by decide) (by decide)

def c19ae39cfccafce7f : Rule (edge c1c8bbaa1fe7b7347) :=
  labelled_rule c1c8bbaa1fe7b7347 c4038fb9b25c265fd ccd37b1464522af8c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @cabc8aae16e8bb00b) (by decide) (by decide)

def cf7beb8e5322db061 : Rule (edge cd40e23f9516ffa10) :=
  labelled_rule cd40e23f9516ffa10 c2ee9d6fa288facb0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c6abc04017bf5948b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6f4f301fb6645272 : Rule (edge ce871356247470d95) :=
  labelled_rule ce871356247470d95 c506505ea77394bb5 c74cece436e8ac6ef ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cef1d86588631cc59) (by decide) (by decide)

def c1321ece5521a2412 : Rule (edge ce871356247470d95) :=
  labelled_rule ce871356247470d95 c23c160a343dda29e ccd37b1464522af8c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @cabc8aae16e8bb00b) (by decide) (by decide)

theorem c38d4b44808e9de8a : Universal (edge c7331110b06cf446d) 19 :=
  combine_pieces c7331110b06cf446d c93b14bb413803bef c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 12 (by exact @ca8cc91cba6c44042) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

def c9ba74ddd09c05491 : Rule (edge c5deec50cfd77b389) :=
  labelled_rule c5deec50cfd77b389 c506505ea77394bb5 ca3b71a8bdad39a2b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c723636677604c06d) (by decide) (by decide)

def cbc876e270ee22b8f : Rule (edge c5deec50cfd77b389) :=
  labelled_rule c5deec50cfd77b389 c333a878e83ea8d96 c1cce1003aad0d521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c62bca43aaaa72bc1) (by decide) (by decide)

def cb1516613d08a17d3 : Rule (edge c6a92c7c1f4829b7d) :=
  labelled_rule c6a92c7c1f4829b7d c506505ea77394bb5 c41c40f79e1069429 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cd5d0cbd61b747268) (by decide) (by decide)

def c534650d84b2e341a : Rule (edge c6a92c7c1f4829b7d) :=
  labelled_rule c6a92c7c1f4829b7d c4038fb9b25c265fd c1cce1003aad0d521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c62bca43aaaa72bc1) (by decide) (by decide)

def c750a4d83653d5ed6 : Rule (edge c315a8b6b41549999) :=
  labelled_rule c315a8b6b41549999 c23c160a343dda29e c1cce1003aad0d521 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c62bca43aaaa72bc1) (by decide) (by decide)

theorem c519852e2fa6c3590 : Universal (edge cacaae7f4bf6cbd7a) 20 :=
  combine_pieces cacaae7f4bf6cbd7a c5920c1f4104867f2 c6bb25e3c4a77cb4f ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 12 (by exact @c7bcb334011092782) (by exact @cf8f8830627eb70e6) (by decide) (by decide)

def c5752657df08593b9 : Rule (edge cf13aedc6a4379da7) :=
  labelled_rule cf13aedc6a4379da7 c333a878e83ea8d96 c5803ce7e2d13e4f1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c5ef8e51e1b55b803) (by decide) (by decide)

def c9171bb6e24c8e541 : Rule (edge c69b5e50dc3b6ff13) :=
  labelled_rule c69b5e50dc3b6ff13 c506505ea77394bb5 cbeb784bbf143d076 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cc755469994a8da9b) (by decide) (by decide)

def c6aef2e01305a7526 : Rule (edge c0263fe2e556288ab) :=
  labelled_rule c0263fe2e556288ab c506505ea77394bb5 c0859d8bb90f8dd85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c080941558458966f) (by decide) (by decide)

def c9663100ce2362d5c : Rule (edge c17f902d249816877) :=
  labelled_rule c17f902d249816877 c506505ea77394bb5 c49eef9924f4f152b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c109dd40f9fd4dde2) (by decide) (by decide)

def ca98854309dc7b08f : Rule (edge c9b68136547c7ff2f) :=
  labelled_rule c9b68136547c7ff2f c7405977c667aa96e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c1867959f3cb216d8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd5d262464e1d52f1 : Universal (edge c966bfe0e499b883b) 11 :=
  by_window ([cbb249d7b1a2c37e8, c8bea219a65dd8c0a] : List (Rule (edge c966bfe0e499b883b))).get 11 0 4 (by decide) (by decide)

def ce269f254858d0039 : Rule (edge c5053912c1bbf2348) :=
  labelled_rule c5053912c1bbf2348 ce3deb0aaa3c32047 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    19 0 (by exact @ca488686db17afabb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8c6b99f069bea6d3 : Rule (edge c9f8bb8a6ad7e0255) :=
  labelled_rule c9f8bb8a6ad7e0255 c287763cc3163a99a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @ce737eb393aa11a13) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5d26391456d266a4 : Rule (edge cac45880fc3c23984) :=
  labelled_rule cac45880fc3c23984 c1f096aee7bec88c4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c717ee340ee776144) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c505abf7216837046 : PortOrder.Rule (edge cac45880fc3c23984) :=
  PortOrder.labelled cac45880fc3c23984 (PortOrder.four 4 0 13 0) (PortOrder.four 4 0 16 0) (PortOrder.four 17 0 16 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @c4fda4138b6609e31) (by exact @c7227043c9b76d235))
    c8835b18bcf6a1df2 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cac45880fc3c23984.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 ca94c53015539b57a c506505ea77394bb5) p)) (c8835b18bcf6a1df2 e.1) (c8835b18bcf6a1df2 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ca26fd09aa1162071 : Universal (edge c264dddd44e15f2a7) 19 :=
  combine_pieces c264dddd44e15f2a7 c34528b204d6d708e caeb68b79109ec37f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 14 (by exact @ccd00be39ba661236) (by exact @c4cd39b3f7a6e9647) (by decide) (by decide)

def ca206f2ab7ed409dc : Rule (edge cc23d62a61c0cc7e1) :=
  labelled_rule cc23d62a61c0cc7e1 c3b6e140063d89637 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @cc65646022cc90ae5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf8a6d8729562cb74 : Rule (edge ce89d9ed73d7d5a44) :=
  labelled_rule ce89d9ed73d7d5a44 cd69d350a9a0d214a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cd1a889737e38d8a5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9f66917a4256ffbb : Rule (edge c70cad6effaeaa9de) :=
  labelled_rule c70cad6effaeaa9de cc41115d31640a09c c208d5988094fd77a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c531d89ddfd732936) (by exact @c9701d2d8f04f5a53) (by decide) (by decide)

theorem c9a6c4d38a3a91f05 : Universal (edge c1f6259425f14fee7) 19 :=
  combine_pieces c1f6259425f14fee7 c34528b204d6d708e c2e24559afd291933 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    8 14 (by exact @ccd00be39ba661236) (by exact @cf8e56d1abc4f71f2) (by decide) (by decide)

def c66e9401054159c68 : Rule (edge c255b5dbb99346542) :=
  labelled_rule c255b5dbb99346542 c4038fb9b25c265fd cbd55ef5634f78c8d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3]).get
    4 8 (by exact @cc08c759421f57f75) (by exact @c23b8c1b1f88d9080) (by decide) (by decide)

def c2e1c07566e5cec3b : Rule (edge ccaa936130dfa6e9b) :=
  labelled_rule ccaa936130dfa6e9b c3616f6e4ac554b05 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c83180da294e92bd1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4a86b37954ccac4f : Rule (edge c4a4069dd9142a24c) :=
  labelled_rule c4a4069dd9142a24c c23c160a343dda29e cbd55ef5634f78c8d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inl 3, .inl 4]).get
    5 8 (by exact @c3eac7d81e22cfc6b) (by exact @c23b8c1b1f88d9080) (by decide) (by decide)

def c7b1006a07e239030 : Rule (edge c27e9ffcee3ec83e5) :=
  labelled_rule c27e9ffcee3ec83e5 c86df479e7742e0d8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @cd6cc7d180710738a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9d1f8b91893fc7e9 : Rule (edge c9bbb3bd48418958c) :=
  labelled_rule c9bbb3bd48418958c c333a878e83ea8d96 caea2234528555f82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8)]).get
    3 9 (by exact @c23283b870e88006f) (by exact @c82c40d3e1b197335) (by decide) (by decide)

theorem c8abf71d73edb6d43 : Universal (edge c2fac6a7890a83425) 20 :=
  combine_pieces c2fac6a7890a83425 c93b14bb413803bef c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 13 (by exact @ca8cc91cba6c44042) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def cef9e2dddba7b91bc : Rule (edge c18ea845f7d8ce271) :=
  labelled_rule c18ea845f7d8ce271 c4038fb9b25c265fd caea2234528555f82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c82c40d3e1b197335) (by decide) (by decide)

def cda2b6774364cf923 : Rule (edge cd0eec0b956fd8efd) :=
  labelled_rule cd0eec0b956fd8efd c333a878e83ea8d96 c78388cc03dc6a7f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @caff4fd9e66167c0a) (by decide) (by decide)

theorem c93e3ab89e34b7a2b : Universal (edge c0b22bc88e1ba554a) 21 :=
  combine_pieces c0b22bc88e1ba554a c5920c1f4104867f2 c72a95c2759a3df72 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @c7bcb334011092782) (by exact @cb66b0028285dbbec) (by decide) (by decide)

def c1296028b1a27561a : Rule (edge c0b117ba11e5a5df7) :=
  labelled_rule c0b117ba11e5a5df7 c6908af8c87dfe9b6 cdedd416d164ddea4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2]).get
    4 13 (by exact @cad6b16d14ebaaee9) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

def cdaaea1ccfec7fd63 : Rule (edge c3fb6a5fad91d3a9d) :=
  labelled_rule c3fb6a5fad91d3a9d c23c160a343dda29e cc29bd1f2ddfd42d2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c54477adfe165d111) (by decide) (by decide)

theorem c45a1c6783bf2eedd : Universal (edge c7e84a360dba44b74) 11 :=
  by_window ([c05d900b71ee974e3, cbad1907718cc8a52] : List (Rule (edge c7e84a360dba44b74))).get 11 0 4 (by decide) (by decide)

def c3f379b500b143c61 : Rule (edge ce2d80bf951d28acd) :=
  labelled_rule ce2d80bf951d28acd c0c794f79d826723f cdedd416d164ddea4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    10 13 (by exact @c2bda9f4baf704263) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

def c21e597536ab14f8c : Rule (edge cb02f329a312f80cd) :=
  labelled_rule cb02f329a312f80cd c8e0da896c6547542 cdedd416d164ddea4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 13 (by exact @cf0e7794b3c78f130) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

theorem c7bfb2fa29317ed90 : Universal (edge c748f5362a7e7c7aa) 8 :=
  LeafCertificates.relabel c748f5362a7e7c7aa c4ab210408f043ec9 ([0, 1, 2, 3, 4, 5, 6, 7]).get true (by decide) (by decide) (by exact @caae491bf0865a9b3) (by decide)

theorem cbffea8e71758e604 : Universal (edge cdeee31a2fc84d9d5) 13 :=
  by_window ([caaa6e8a1336e3da4, cef062710447bfc85] : List (Rule (edge cdeee31a2fc84d9d5))).get 13 3 4 (by decide) (by decide)

theorem c345d902d63b98035 : Universal (edge c862a82ef2a048983) 11 :=
  by_window ([c9bcde562d80f87cf, c74aea2a9efb6162b] : List (Rule (edge c862a82ef2a048983))).get 11 2 4 (by decide) (by decide)

def cab353bc9f3fcfed5 : Rule (edge c7fb37e8086f254e6) :=
  labelled_rule c7fb37e8086f254e6 c23c160a343dda29e c718cde28ceb85db4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 9 (by exact @c3eac7d81e22cfc6b) (by exact @c71f8ee6e417ae2da) (by decide) (by decide)

def ca0b2237bfb78dd57 : Rule (edge cdae562db2e485a76) :=
  labelled_rule cdae562db2e485a76 c4038fb9b25c265fd c718cde28ceb85db4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c71f8ee6e417ae2da) (by decide) (by decide)

theorem c2bdc2646647b1eef : Universal (edge c8e8ff38463e16155) 16 :=
  by_window ([ce1943e44d1c63b35, c6984d60468b6e66c] : List (Rule (edge c8e8ff38463e16155))).get 16 0 7 (by decide) (by decide)

theorem c2e1eea48865048fd : Universal (edge cc7ac7804b3d6750c) 17 :=
  by_window ([c891a1e92bc71c83a, c136a012994b1e61e] : List (Rule (edge cc7ac7804b3d6750c))).get 17 1 8 (by decide) (by decide)

theorem c6b817797a9887728 : Universal (edge c34ae64f0e0c4b4e4) 15 :=
  by_window ([cf8685f2efa9578ed, cb1ce902393d4b7fb] : List (Rule (edge c34ae64f0e0c4b4e4))).get 15 4 4 (by decide) (by decide)

theorem cf4f7f3ab17c31f95 : Universal (edge c484ab698c40d02d3) 17 :=
  by_window ([cd581c8c16815d873, c88b71e63a1de77ee] : List (Rule (edge c484ab698c40d02d3))).get 17 5 4 (by decide) (by decide)

theorem c8c97a99b072966ee : Universal (edge cf0cc0ed78b44d55a) 14 :=
  by_window ([c9e03781cc6ba7f08, c9903f9d3317e8e30] : List (Rule (edge cf0cc0ed78b44d55a))).get 14 0 7 (by decide) (by decide)

def c2186a6e27a3965d7 : Rule (edge c6891465e8a64ded2) :=
  labelled_rule c6891465e8a64ded2 c483ef725bee35b2c cdedd416d164ddea4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 13 (by exact @c76a96d370f46f300) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

theorem ce5d6659d8fc32e64 : Universal (edge c30b6afa63594e680) 14 :=
  by_window ([cbaefc995ec21461a, cbadb775de7a5b7dc] : List (Rule (edge c30b6afa63594e680))).get 14 3 4 (by decide) (by decide)

def c6578eccc4701730e : Rule (edge c427f2b3e2d95b0e8) :=
  labelled_rule c427f2b3e2d95b0e8 cdd77832f19c984a6 cdedd416d164ddea4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 13 (by exact @cef872b097388ee0d) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

theorem c30ea96535ebe7a81 : Universal (edge c6ff6860c2d07fded) 18 :=
  by_window ([cc1b36db6deff2f6f, c7530253c04a872df] : List (Rule (edge c6ff6860c2d07fded))).get 18 1 7 (by decide) (by decide)

def c6c98aa24e039913f : Rule (edge c94ad71f6e8c1ece8) :=
  labelled_rule c94ad71f6e8c1ece8 c23c160a343dda29e c13f3c88b10a63b7a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @c8d75894df20300d5) (by decide) (by decide)

theorem cd3fe73de6fd3feb5 : Universal (edge c5911d5864bf73737) 13 :=
  by_window ([c54c0f631e8f23018, c631ae50f623ac52d, c8b32fabfa8d19bf5] : List (Rule (edge c5911d5864bf73737))).get 13 3 3 (by decide) (by decide)

theorem ce26a07cd1d5cb346 : Universal (edge c23e8fc911a043480) 15 :=
  by_window ([c559158475fe633ef, c898ca0a9d86cd777] : List (Rule (edge c23e8fc911a043480))).get 15 7 1 (by decide) (by decide)

theorem c37a0065287eaaa9c : Universal (edge c5779427ccc893a84) 11 :=
  by_window ([c9f277cc37db5893e, cc808e1026aca1937, c132e107f3c05b0ae] : List (Rule (edge c5779427ccc893a84))).get 11 3 2 (by decide) (by decide)

theorem ce936bd4adad02a2d : Universal (edge c3977dcc43dce80e1) 9 :=
  by_window ([c04bf58d83715040c, cd9808e42a89bc744] : List (Rule (edge c3977dcc43dce80e1))).get 9 3 2 (by decide) (by decide)

def cb7895463c2c01ebd : Rule (edge cf678f34065282235) :=
  labelled_rule cf678f34065282235 c083dee2cdd950264 c40e250419898a2cf ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inl 8, .inl 9, .inr (.inl 2)]).get
    13 3 (by exact @c66d6a086c44f407f) (by exact @c4c609de53844f53f) (by decide) (by decide)

def c15014966c7fbb6b3 : Rule (edge cf5c54c5ec6446504) :=
  labelled_rule cf5c54c5ec6446504 c506505ea77394bb5 c3ac4052be41c0a96 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c59aa28d45a0f063c) (by decide) (by decide)

def c4c99cfb649b3aa8f : Rule (edge cf5c54c5ec6446504) :=
  labelled_rule cf5c54c5ec6446504 c083dee2cdd950264 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 0 (by exact @c66d6a086c44f407f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce7278afd67c29e0d : Rule (edge cb634303044b604c9) :=
  labelled_rule cb634303044b604c9 c083dee2cdd950264 c34c77c07615c167f ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 8, .inl 9, .inr (.inl 5), .inr (.inl 6)]).get
    13 11 (by exact @c66d6a086c44f407f) (by exact @c447d511931adee0e) (by decide) (by decide)

def c2b33261435e8cc70 : Rule (edge c8e4d28b7fe012362) :=
  labelled_rule c8e4d28b7fe012362 c083dee2cdd950264 ce75d81ef3b194f21 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 8, .inl 9, .inr (.inl 5)]).get
    13 9 (by exact @c66d6a086c44f407f) (by exact @c21a15633ecf9bde6) (by decide) (by decide)

theorem ca2b4c4bd533aa862 : Universal (edge c73173a00077b5e25) 13 :=
  by_window ([c132bc31798866bcf, c4316b05c39d2b670] : List (Rule (edge c73173a00077b5e25))).get 13 1 5 (by decide) (by decide)

def cc6ac0a1506d51f8d : Rule (edge cf38f8d999d94dab0) :=
  labelled_rule cf38f8d999d94dab0 c333a878e83ea8d96 ce715d269622cd020 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @c939eaa6c9bd3c504) (by decide) (by decide)

noncomputable def cf8fc81de0c0e45cd : PortOrder.Rule (edge c4852a6818746e37b) :=
  PortOrder.labelled c4852a6818746e37b (PortOrder.four 0 3 11 0) (PortOrder.four 0 3 13 0) (PortOrder.four 0 14 13 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78fef8bea53a8bad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c78fef8bea53a8bad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @ce6571bbb16d35aa1) (by exact @c7227043c9b76d235))
    c85e5727d37a62be3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4852a6818746e37b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c78fef8bea53a8bad c506505ea77394bb5) p)) (c85e5727d37a62be3 e.1) (c85e5727d37a62be3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def ccd1efb0405984a38 : PortOrder.Rule (edge cdbfc372257078bf0) :=
  PortOrder.labelled cdbfc372257078bf0 (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 13 0) (PortOrder.four 0 15 13 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c78fef8bea53a8bad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c78fef8bea53a8bad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ce6571bbb16d35aa1) (by exact @c7227043c9b76d235))
    c98e7c0a4d4886065 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdbfc372257078bf0.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c78fef8bea53a8bad c506505ea77394bb5) p)) (c98e7c0a4d4886065 e.1) (c98e7c0a4d4886065 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def cb46ff30971cc9351 : PortOrder.Rule (edge caf303588d1f6306b) :=
  PortOrder.labelled caf303588d1f6306b (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 13 0) (PortOrder.four 0 16 13 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c78fef8bea53a8bad c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c78fef8bea53a8bad c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @ce6571bbb16d35aa1) (by exact @c7227043c9b76d235))
    c2c3164af591ea017 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caf303588d1f6306b.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c78fef8bea53a8bad c506505ea77394bb5) p)) (c2c3164af591ea017 e.1) (c2c3164af591ea017 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

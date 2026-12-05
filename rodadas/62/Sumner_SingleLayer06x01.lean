import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c2c2d3d94500c3c13 : Rule (edge c83628180a25f31f7) :=
  labelled_rule c83628180a25f31f7 c506505ea77394bb5 c08eb4ad1585acdd8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7b74b6cc9316be50) (by decide) (by decide)

def cf0b6e26dfe09e18f : Rule (edge c83628180a25f31f7) :=
  labelled_rule c83628180a25f31f7 c9df92053e5f129de c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c9045edcdbafc8ba1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0a92622b99c8aa38 : Universal (edge c01fd8ededcf384ec) 29 :=
  ScoreSeed.by_scores ([cc4b2cf3fa919091a, cf4bf83a89e6ce5f2] : List (Rule (edge c01fd8ededcf384ec))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge c01fd8ededcf384ec) (E:=edge cfe389ce76df512f5) (by decide) c19cc7a9bef825ecc (by decide))

theorem c912bc866c165d60d : Universal (edge c8caa6e8fe3dc9524) 31 :=
  ScoreSeed.by_scores ([ca301368e94a19a76, c9e47f0c6379bf56f] : List (Rule (edge c8caa6e8fe3dc9524))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c8caa6e8fe3dc9524) (E:=edge c5970e849065a5bfb) (by decide) c02b9aa633ec7424f (by decide))

theorem cf1ca492fecb634dc : Universal (edge cb015b1cfe4849575) 33 :=
  ScoreSeed.by_scores ([c0a48bd525d415e5e, c26584a6497395d25] : List (Rule (edge cb015b1cfe4849575))).get 33 14 20 (by decide) (PortOrder.turn_middle (D:=edge cb015b1cfe4849575) (E:=edge cc10bba66410c14d4) (by decide) c3c5ed87b33848745 (by decide))

def c74485c2ca95481b8 : Rule (edge cb2615258f37055a9) :=
  labelled_rule cb2615258f37055a9 c438a9aa0490153f3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c0666b66a49c76f7e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd9ee9760ff3307ca : Rule (edge cb2615258f37055a9) :=
  labelled_rule cb2615258f37055a9 c506505ea77394bb5 c5b03f367555f2710 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c19acca1467b5c5c9) (by decide) (by decide)

theorem c524ef42d0378768d : Universal (edge cb4d4c2aff1bc080c) 22 :=
  combine_pieces cb4d4c2aff1bc080c c51fe8eb05e5fedac ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c98208a2b1390a658) (by exact @c68464053bd157197) (by decide) (by decide)

def c1ce45b960e122efb : Rule (edge c853f10b8127efa22) :=
  labelled_rule c853f10b8127efa22 c39331cd282ba56d3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 0 (by exact @c55bdbdb829bdc10c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cbf5341d52d2696ff : Universal (edge c2de7984790cc8f3e) 31 :=
  ScoreSeed.by_scores ([c67d41ad83ebd56e1, caad45158dbb8a7fc] : List (Rule (edge c2de7984790cc8f3e))).get 31 13 18 (by decide) c7f68b81d068ccaf6

theorem c74300b0fe4835f04 : Universal (edge c71cb3d2b7b30b9ce) 20 :=
  ScoreSeed.by_scores ([cb0c245bb9d23fe00, ce3a81909dfce89de, ce3d725760fbc153c] : List (Rule (edge c71cb3d2b7b30b9ce))).get 20 6 11 (by decide) (PortOrder.turn_middle (D:=edge c71cb3d2b7b30b9ce) (E:=edge ca9d27c848901ed99) (by decide) c7d23ed0495c12cee (by decide))

def cf3592809ec247e38 : Rule (edge c2d1a31d7ade59762) :=
  labelled_rule c2d1a31d7ade59762 ca167fbee32dc25e0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c784f2a307ec657c8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c870908d9fee01d53 : Rule (edge c2d1a31d7ade59762) :=
  labelled_rule c2d1a31d7ade59762 c506505ea77394bb5 ca70ca9d3b1731862 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c68793da21bc28035) (by decide) (by decide)

def ce21565df40ca42b7 : Rule (edge c2d1a31d7ade59762) :=
  labelled_rule c2d1a31d7ade59762 c610b7f39ce6e06a1 c479ec6498e4e3554 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @caad8018d07dc7ac1) (by decide) (by decide)

theorem cb1c0e6cb683f6ef8 : Universal (edge cf9afa69724ed1c1d) 18 :=
  by_window ([cacc4b964d8db0c48, cb586422bb2a15f23] : List (Rule (edge cf9afa69724ed1c1d))).get 18 7 0 (by decide) (by decide)

def c06b1f6fd2f1ef009 : Rule (edge c6a104a79f1334dee) :=
  labelled_rule c6a104a79f1334dee c8fc51f7eb37c7936 c479ec6498e4e3554 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @caad8018d07dc7ac1) (by decide) (by decide)

theorem cae0562e582a7b52a : Universal (edge cfa556f3abea5571a) 33 :=
  ScoreSeed.by_scores ([cb6ed2b85a54b3646, cc9b225211c4e59da] : List (Rule (edge cfa556f3abea5571a))).get 33 14 20 (by decide) ca537baecd7eab039

def c0d8eda7fd3ca960a : Rule (edge c9969e3f533dd1769) :=
  labelled_rule c9969e3f533dd1769 c506505ea77394bb5 c24f6870cfdcc5b0c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c82af922871d16f2e) (by decide) (by decide)

def cbe040ebbe61a90a1 : Rule (edge c9969e3f533dd1769) :=
  labelled_rule c9969e3f533dd1769 c23c160a343dda29e caacdd80dd13daeee ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @c18d5c430b921cbbb) (by decide) (by decide)

theorem c1e9d5b2be5bd1b20 : Universal (edge c7df8c8389abae15e) 21 :=
  ScoreSeed.by_scores ([c53f3d74593301ea0, c9d92ca2d573bbcb5, c9e09971b283c0341] : List (Rule (edge c7df8c8389abae15e))).get 21 6 11 (by decide) cc13f3fea68906384

theorem c95adfc7aa04ab1c7 : Universal (edge c73fd7d8dbb23476a) 20 :=
  ScoreSeed.by_scores ([cef48b3d29319f6e0, c5e738d3f4f1fed52] : List (Rule (edge c73fd7d8dbb23476a))).get 20 9 11 (by decide) (PortOrder.turn_middle (D:=edge c73fd7d8dbb23476a) (E:=edge c990bde1729edfa88) (by decide) c9124fb91eb951eef (by decide))

noncomputable def cf1457fa6cc8af70d : PortOrder.Rule (edge c0197c66d991064ba) :=
  PortOrder.labelled c0197c66d991064ba (PortOrder.four 0 3 13 0) (PortOrder.four 0 4 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd7364251dd167401 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 cd7364251dd167401 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cf99e9723354afafa) (by exact @c7227043c9b76d235))
    c44deca5feff035a4 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0197c66d991064ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 cd7364251dd167401 c506505ea77394bb5) p)) (c44deca5feff035a4 e.1) (c44deca5feff035a4 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c77abd2fd95d6a0fe : PortOrder.Rule (edge c0197c66d991064ba) :=
  PortOrder.labelled c0197c66d991064ba (PortOrder.four 4 0 12 0) (PortOrder.four 4 0 14 0) (PortOrder.four 16 0 14 0)
    (PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5f37b9a302613d11 c506505ea77394bb5) (PortOrder.four_bounds c4038fb9b25c265fd c506505ea77394bb5 c5f37b9a302613d11 c506505ea77394bb5 (by exact @cc08c759421f57f75) (by exact @c7227043c9b76d235) (by exact @c056838da812873fc) (by exact @c7227043c9b76d235))
    cbf144ed85d225210 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c0197c66d991064ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c4038fb9b25c265fd c506505ea77394bb5 c5f37b9a302613d11 c506505ea77394bb5) p)) (cbf144ed85d225210 e.1) (cbf144ed85d225210 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4699715a5e9e6b57 : Universal (edge ce3791dfb46f8b5df) 18 :=
  ScoreSeed.by_scores ([cbe1c56286e2af63a, c18d270b89ce0d42a, c0500001ac4dd38e3] : List (Rule (edge ce3791dfb46f8b5df))).get 18 7 9 (by decide) (PortOrder.turn_middle (D:=edge ce3791dfb46f8b5df) (E:=edge c1f778bf5ca77601d) (by decide) cda821d9cdf1ac381 (by decide))

def cd5670763dd5b9afb : Rule (edge c4ad45b036838b27d) :=
  labelled_rule c4ad45b036838b27d c506505ea77394bb5 c0362373c384342fa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cba5abb2349f103b4) (by decide) (by decide)

def cf556889d721a847f : Rule (edge cd8d7cd49e045951f) :=
  labelled_rule cd8d7cd49e045951f c506505ea77394bb5 c2109c64437cdb6aa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9fafa8cbcf6afbe1) (by decide) (by decide)

def c8446cb97c280d6c5 : Rule (edge c95e5ab03a5625f61) :=
  labelled_rule c95e5ab03a5625f61 c506505ea77394bb5 cb6c55463b0f35f63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c6f0cbb9e87a243f8) (by decide) (by decide)

def c6aa4a8a279f9db35 : Rule (edge c53f7fccb5829264e) :=
  labelled_rule c53f7fccb5829264e c506505ea77394bb5 c722f2c7b60163d8a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @ce78b032b347533b0) (by decide) (by decide)

def cf779ed542b6cc9cf : Rule (edge c7f734e7641fa5812) :=
  labelled_rule c7f734e7641fa5812 c11c36739d7459ffe c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c5c1327858133c184) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4328209f66ea6f72 : Rule (edge c7f734e7641fa5812) :=
  labelled_rule c7f734e7641fa5812 c506505ea77394bb5 c62b7b83e00116584 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @caf264717f20dcc93) (by decide) (by decide)

def cfd6574766adb50c6 : Rule (edge c9b4eeaea80f09453) :=
  labelled_rule c9b4eeaea80f09453 c506505ea77394bb5 cecc45c347efa17b8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c0a08ac97a94462f9) (by decide) (by decide)

def c621996454d20c229 : Rule (edge c62184c68ff890d51) :=
  labelled_rule c62184c68ff890d51 c506505ea77394bb5 cdce0a9f68ad90f12 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c35f6fe9de5914dee) (by decide) (by decide)

def c81e09a03e90a2083 : Rule (edge ceb989208f5822c67) :=
  labelled_rule ceb989208f5822c67 c506505ea77394bb5 c6643648a067bb9fb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c6450a465f0c40a63) (by decide) (by decide)

def c31bb182d512811ca : Rule (edge c8d0c1726607666aa) :=
  labelled_rule c8d0c1726607666aa c506505ea77394bb5 c3187f7f89bdb184f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c617365b80d2a7ca1) (by decide) (by decide)

noncomputable def ce09a1bdbc78553c7 : PortOrder.Rule (edge caf293434fb90a9a6) :=
  PortOrder.labelled caf293434fb90a9a6 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c929533b95520af77 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c929533b95520af77 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cae1b13cf0e2199d8) (by exact @c7227043c9b76d235))
    c2d4c11455e1eb546 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show caf293434fb90a9a6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c929533b95520af77 c506505ea77394bb5) p)) (c2d4c11455e1eb546 e.1) (c2d4c11455e1eb546 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c252556cb9ecafcd7 : PortOrder.Rule (edge cdeb061173c41f7b5) :=
  PortOrder.labelled cdeb061173c41f7b5 (PortOrder.four 0 4 14 0) (PortOrder.four 0 4 18 0) (PortOrder.four 0 18 18 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6393ae6ffb7c86ab c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c6393ae6ffb7c86ab c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @c551d1e87faee4c9d) (by exact @c7227043c9b76d235))
    c6a61f30c42212bf0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdeb061173c41f7b5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c6393ae6ffb7c86ab c506505ea77394bb5) p)) (c6a61f30c42212bf0 e.1) (c6a61f30c42212bf0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c8d20681662ba3851 : Rule (edge c80dd656dd0de2710) :=
  labelled_rule c80dd656dd0de2710 c506505ea77394bb5 ca77dc88dc3d8dcc4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb30fbbe3ab580c6c) (by decide) (by decide)

def c1b9fc88b3d4c31d0 : Rule (edge c80dd656dd0de2710) :=
  labelled_rule c80dd656dd0de2710 c63a7c4835f0c2abb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c02fa851a6bf303f6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c51ee9a7cc89ad080 : Universal (edge c6e8cb67a7235a050) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6e8cb67a7235a050))).get ([cf2697a3fc397d9b7] : List (PortOrder.Rule (edge c6e8cb67a7235a050))).get 42 21 (by decide) (by decide) (by decide)

theorem c742e243ba93eee44 : Universal (edge cf9bb9c57d77f7e2c) 29 :=
  ScoreSeed.by_scores ([ce026d65b5ddcdd01, c13a0bb1f8a07eec6] : List (Rule (edge cf9bb9c57d77f7e2c))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge cf9bb9c57d77f7e2c) (E:=edge cbeac15d2ab78517b) (by decide) cf6b294c3a8e4eeb7 (by decide))

theorem c6874f9d02a64ddf6 : Universal (edge c207cf4f78e1f61b4) 31 :=
  ScoreSeed.by_scores ([cd77a10772c605d05, c10497552928ebe4d] : List (Rule (edge c207cf4f78e1f61b4))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c207cf4f78e1f61b4) (E:=edge cb85ec4e2bd6d6d1c) (by decide) c67142e5574d36d01 (by decide))

def ce4356d6ba361ae48 : Rule (edge c38eabd4c8a843d1a) :=
  labelled_rule c38eabd4c8a843d1a c506505ea77394bb5 c90e42c4a77debb4c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c4163a736bf50e740) (by decide) (by decide)

def c10b5199a36a7744e : Rule (edge c17697cd87351b6cf) :=
  labelled_rule c17697cd87351b6cf c506505ea77394bb5 c71a4604635dbc393 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c03253783e09ed9b6) (by decide) (by decide)

def cd39c65c3b65207d4 : Rule (edge cbe62eb7125aa2ca5) :=
  labelled_rule cbe62eb7125aa2ca5 cb03314d57b28e51f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c4d4a53734c74386c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5841078a3990aed9 : Rule (edge cbe62eb7125aa2ca5) :=
  labelled_rule cbe62eb7125aa2ca5 c506505ea77394bb5 cbda428560399c205 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c0d5579e94dbe04e0) (by decide) (by decide)

theorem cc5208171af4dc2ce : Universal (edge c1e728e92381830d0) 22 :=
  combine_pieces c1e728e92381830d0 c51fe8eb05e5fedac ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c98208a2b1390a658) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c1d59a8b3f36c5e3d : Universal (edge c3adc3a51f5ef20b7) 31 :=
  ScoreSeed.by_scores ([cf3af4851f172a617, cac8969c0e1c9e423] : List (Rule (edge c3adc3a51f5ef20b7))).get 31 13 18 (by decide) ceead9a8f2cd88d5d

def c92054d54787fbf94 : Rule (edge cf198b25b02367e28) :=
  labelled_rule cf198b25b02367e28 c506505ea77394bb5 c9c96dc0178427c2a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cbea145ad9d50682a) (by decide) (by decide)

def c130f44831a2bb359 : Rule (edge c1adcc1814e0bb7e9) :=
  labelled_rule c1adcc1814e0bb7e9 c506505ea77394bb5 cd8f8eb9d37f1c952 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c99800dcd9b857b85) (by decide) (by decide)

def c9b71c5792f89512b : Rule (edge ca10e7b0edbb31585) :=
  labelled_rule ca10e7b0edbb31585 c65e947ccdeaa7286 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cec89b8f91f927fad) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbc99df0232cccb71 : Rule (edge ca10e7b0edbb31585) :=
  labelled_rule ca10e7b0edbb31585 c506505ea77394bb5 cc7052961680c87f5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c94d727f6f1accc77) (by decide) (by decide)

def cc48ca4616ec5a716 : Rule (edge ca10e7b0edbb31585) :=
  labelled_rule ca10e7b0edbb31585 c610b7f39ce6e06a1 c5764b5eda9537ce7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c64c78cc746a962e1) (by decide) (by decide)

def c65e29e3394a06c6f : Rule (edge c2686d1a82310797c) :=
  labelled_rule c2686d1a82310797c c8fc51f7eb37c7936 c5764b5eda9537ce7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c64c78cc746a962e1) (by decide) (by decide)

theorem ce2f9fd900c4892fc : Universal (edge c683bb920bda36d31) 20 :=
  combine_pieces c683bb920bda36d31 c9cabb513db3437f1 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @c53db589d628dc4bf) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c33c80387d789a1df : Universal (edge c88231e3916e0bffc) 20 :=
  by_window ([caa335392a385c4d8, c93112755ac79820a] : List (Rule (edge c88231e3916e0bffc))).get 20 0 10 (by decide) (by decide)

def c09e6076fae5142cf : Rule (edge caedfcd7d4a61e114) :=
  labelled_rule caedfcd7d4a61e114 c506505ea77394bb5 c2566567e1fe2631d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c91ae63d0fc43d9b1) (by decide) (by decide)

def c3a1ef69688117a3b : Rule (edge caedfcd7d4a61e114) :=
  labelled_rule caedfcd7d4a61e114 c23c160a343dda29e c08783f96cb2b947b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @cef64ba5da3d0705a) (by decide) (by decide)

theorem cf0c75cd4e99d0f84 : Universal (edge c6443fc4e1d9b6e09) 20 :=
  combine_pieces c6443fc4e1d9b6e09 ccd10b8e0e5131400 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c6818ec0135df508f) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cf199add7cdac1972 : Universal (edge cbb74eeeff018e29d) 20 :=
  by_window ([cf8319c00d99a59bb, cb38e1a468e860b93] : List (Rule (edge cbb74eeeff018e29d))).get 20 0 10 (by decide) (by decide)

theorem cf33c9a4adf39e0a3 : Universal (edge cb23c182c358a1c85) 14 :=
  LeafCertificates.relabel cb23c182c358a1c85 cc531cd430a192b5d ([1, 0, 6, 7, 8, 2, 3, 4, 5, 9]).get false (by decide) (by decide) (by exact @cb600129dadb8cf53) (by decide)

theorem cf7a6fc4c9ad5dbaa : Universal (edge c7291df57051d23dc) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7291df57051d23dc))).get ([c69e575af1ac00d58] : List (PortOrder.Rule (edge c7291df57051d23dc))).get 34 17 (by decide) (by decide) (by decide)

theorem cb945a4dfda6f5e28 : Universal (edge c296f40ff0688c874) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c296f40ff0688c874))).get ([c67361cdcd5bddcaa] : List (PortOrder.Rule (edge c296f40ff0688c874))).get 36 18 (by decide) (by decide) (by decide)

theorem c9ec3d30e5b3e783d : Universal (edge c6875aafc32ba3b30) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6875aafc32ba3b30))).get ([c0d3c120223b87e26] : List (PortOrder.Rule (edge c6875aafc32ba3b30))).get 38 19 (by decide) (by decide) (by decide)

def c211596d7c7feb029 : Rule (edge c40918dbb466a0a0d) :=
  labelled_rule c40918dbb466a0a0d cee20f59a1e8eef3c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c54e0adc54a4ffe28) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c57aa3d5fb043c5b3 : Universal (edge cfb6c7954d948bd3b) 24 := by
  intro V _ R law room; exact single cd731b72283875fc2 R law (by change 24≤_; omega)

noncomputable def c5c797fbb0c731389 : PortOrder.Rule (edge cf619a375d7993063) :=
  PortOrder.labelled cf619a375d7993063 (PortOrder.four 0 4 12 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 16 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c890c4ff437c97b44 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c890c4ff437c97b44 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @ca5113524cf2009c6) (by exact @c7227043c9b76d235))
    c2d4c11455e1eb546 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf619a375d7993063.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c890c4ff437c97b44 c506505ea77394bb5) p)) (c2d4c11455e1eb546 e.1) (c2d4c11455e1eb546 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c26e65a680ef79dbc : Universal (edge cdf7903c96a3377e2) 18 :=
  ScoreSeed.by_scores ([c4f03542e87e5cbf0, cfe0dce866bd74180] : List (Rule (edge cdf7903c96a3377e2))).get 18 8 9 (by decide) (PortOrder.turn_middle (D:=edge cdf7903c96a3377e2) (E:=edge c2e2781613243a802) (by decide) cca4631855ac2d5b4 (by decide))

theorem c07425f81cb1eca5d : Universal (edge cc7a04426b8712f82) 29 :=
  ScoreSeed.by_scores ([c4fa5d0bc82c9309a, ca5ab3c1a69182729] : List (Rule (edge cc7a04426b8712f82))).get 29 13 15 (by decide) (PortOrder.turn_middle (D:=edge cc7a04426b8712f82) (E:=edge c0ce9b6065f113711) (by decide) cd5ebffd1b6ce41a4 (by decide))

def cd0a843bf9cbd3260 : Rule (edge cec989a2ba74f3943) :=
  labelled_rule cec989a2ba74f3943 c506505ea77394bb5 ca9b0e9aa35844631 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cf94931ca644602b7) (by decide) (by decide)

theorem cf848422d9f272e61 : Universal (edge c232a8b8f6a356113) 33 :=
  ScoreSeed.by_scores ([c4123b2da02347205, c99de711245bafdf4, c1782f9523788d002] : List (Rule (edge c232a8b8f6a356113))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c232a8b8f6a356113) (E:=edge c274e674ee1af21d4) (by decide) c25e5651b1579c1f6 (by decide))

theorem c9d80cdda1f66521b : Universal (edge ce7f72c91f4b7823a) 35 :=
  ScoreSeed.by_scores ([caa3f5a7238f8e74f, c38c53c7786b8a050, c933cead4973cc732] : List (Rule (edge ce7f72c91f4b7823a))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge ce7f72c91f4b7823a) (E:=edge c2ccfe09a2c78f2ef) (by decide) c7a2a9e5ac076fb90 (by decide))

def c6569887066ff1616 : Rule (edge c74c62e82eba5cd8f) :=
  labelled_rule c74c62e82eba5cd8f c112390b0affdaf12 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c2a5a2be9693f2724) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c58e7124d597e9a35 : Rule (edge c74c62e82eba5cd8f) :=
  labelled_rule c74c62e82eba5cd8f c506505ea77394bb5 c0600a6ec7d318cae ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cd4de61ad7945c0c0) (by decide) (by decide)

def c33af1767379fca4c : Rule (edge c042b56194fa76b97) :=
  labelled_rule c042b56194fa76b97 c506505ea77394bb5 cba742676344200a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c80bff5dc71fadc04) (by decide) (by decide)

def c80ecb604fef9ea35 : Rule (edge cb49cd43966169922) :=
  labelled_rule cb49cd43966169922 c4038fb9b25c265fd cb9c424d0ff4ef61c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c681da6652cf0683b) (by decide) (by decide)

def c0ee1c1dee5625e41 : Rule (edge c47f1965202715c84) :=
  labelled_rule c47f1965202715c84 c23c160a343dda29e cb9c424d0ff4ef61c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c681da6652cf0683b) (by decide) (by decide)

def c360c8cc46929f120 : Rule (edge c298dd55036145811) :=
  labelled_rule c298dd55036145811 c333a878e83ea8d96 c84255c13a820673f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @ca4b771f80be61c44) (by decide) (by decide)

def cb375d83dd91e1658 : Rule (edge c8dd11ba22e8fda82) :=
  labelled_rule c8dd11ba22e8fda82 c506505ea77394bb5 c91a430c52e9e6d9e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cabd8f4c4c425e9e3) (by decide) (by decide)

def cae823db0773209f1 : Rule (edge c529d5f621b76d76c) :=
  labelled_rule c529d5f621b76d76c c506505ea77394bb5 cf1315599159a663c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c949566ff4d474349) (by decide) (by decide)

def c8b940bbae69463c8 : Rule (edge c529d5f621b76d76c) :=
  labelled_rule c529d5f621b76d76c c3f6352820471d48b c4309eb68c944f112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @cd861718e78dd3fa6) (by exact @c45bec61bbd09277b) (by decide) (by decide)

def ca8218f3d6a68f5dc : Rule (edge cf684ff7998428323) :=
  labelled_rule cf684ff7998428323 c506505ea77394bb5 c1fe5f99d3f86308a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c11f253d4b8aeca43) (by decide) (by decide)

def c1080bc28539078c8 : Rule (edge ccdc90ee4077a9a8a) :=
  labelled_rule ccdc90ee4077a9a8a c506505ea77394bb5 c764b268c9d362daf ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf4ba14b94e08ce0c) (by decide) (by decide)

def cec6916d9627a34bd : Rule (edge ca7db14d14aac62fe) :=
  labelled_rule ca7db14d14aac62fe c506505ea77394bb5 c3bbe334a45ec4ee9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c155571581211eae5) (by decide) (by decide)

def c0e62683b0b2e33b5 : Rule (edge c429c4a600b8b6b74) :=
  labelled_rule c429c4a600b8b6b74 c506505ea77394bb5 ccff2b215ca264b19 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf1a4527deb19726d) (by decide) (by decide)

def cbf801f429166e9cd : Rule (edge c0138dd6f6e593a7e) :=
  labelled_rule c0138dd6f6e593a7e c506505ea77394bb5 c74198370ca6f1952 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7)]).get
    0 8 (by exact @c7227043c9b76d235) (by exact @c3b0ea7c434e4429e) (by decide) (by decide)

theorem c9987786da618ab37 : Universal (edge c206d65c9a2d70351) 18 :=
  combine_pieces c206d65c9a2d70351 caf1eff80f7cefc7c ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 6 (by exact @c693499efd46f5699) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem cd8d6f5f22e6d1852 : Universal (edge cc0ca286785bd6243) 33 :=
  PortOrder.by_crossing ([c5cbff578ba8c891e] : List (Rule (edge cc0ca286785bd6243))).get ([cf7df7f24d7a45651] : List (PortOrder.Rule (edge cc0ca286785bd6243))).get 33 16 (by decide) (by decide) (by decide)

theorem c2ed80ecab9e3a15e : Universal (edge c21f1cd413ef535d7) 35 :=
  by_window ([c7328c42b6619a465, ce7b6f82acd5edc2f] : List (Rule (edge c21f1cd413ef535d7))).get 35 12 0 (by decide) (by decide)

def ced887f21d8b94fac : Rule (edge cb462044715601cb5) :=
  labelled_rule cb462044715601cb5 cccc922cd791d05e5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cbc4cbf9a8b8d6000) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb34e9bdfac49447f : Universal (edge ce292d54dc114991a) 10 :=
  by_window ([c98a38354885196f7, c26f99530b0db0e2a, ccd12529cc0909f45] : List (Rule (edge ce292d54dc114991a))).get 10 0 5 (by decide) (by decide)

theorem ca8f29ee9d2b2760e : Universal (edge c5257700d7a24c0cf) 33 :=
  PortOrder.by_crossing ([c5d3f8647b5f7be5b] : List (Rule (edge c5257700d7a24c0cf))).get ([c73c4eb9d3258732e] : List (PortOrder.Rule (edge c5257700d7a24c0cf))).get 33 16 (by decide) (by decide) (by decide)

theorem c4ad50106d69a5bc5 : Universal (edge c51bb47bc1adbca12) 35 :=
  by_window ([c71aab93458c7b880, ce6ac00a1b90b8ff4] : List (Rule (edge c51bb47bc1adbca12))).get 35 11 0 (by decide) (by decide)

theorem cec87bd56b5ee3f7a : Universal (edge c13fab07eddbb4b04) 33 :=
  PortOrder.by_crossing ([cca038ec1027e4570] : List (Rule (edge c13fab07eddbb4b04))).get ([c4cad99cb84181f32] : List (PortOrder.Rule (edge c13fab07eddbb4b04))).get 33 16 (by decide) (by decide) (by decide)

def cd978315e06c5e745 : Rule (edge c7679d6d837ea0dcb) :=
  labelled_rule c7679d6d837ea0dcb c506505ea77394bb5 ca9d6eb8371e0a5c8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c9295a13ba6b3be0d) (by decide) (by decide)

theorem c85de915f838269d4 : Universal (edge c7a2268ec41c323fc) 8 :=
  by_window ([c219674876d4fde03, c780a6c0c30737a8c, ccc5a4ef69349154e, ce5f8f6aabd2ad072] : List (Rule (edge c7a2268ec41c323fc))).get 8 0 4 (by decide) (by decide)

def c0c30d09ea41c18ee : Rule (edge c88d1e627b0761e2c) :=
  labelled_rule c88d1e627b0761e2c c506505ea77394bb5 c8f5896a3536106b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c63527f4691748ba1) (by decide) (by decide)

def c38439f42efff9ba4 : Rule (edge c3dd3162e36d50b82) :=
  labelled_rule c3dd3162e36d50b82 c506505ea77394bb5 c43d9646af2395ac6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c9f31efab7daef301) (by decide) (by decide)

def cbeedaee413fcb23e : Rule (edge cc3ee1309bf13cbd7) :=
  labelled_rule cc3ee1309bf13cbd7 c506505ea77394bb5 cbf835469c4516c25 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cff5ac8b323b6339a) (by decide) (by decide)

theorem c0a5598b37a49ba4b : Universal (edge cecbe151425d84f92) 18 :=
  combine_pieces cecbe151425d84f92 caf1eff80f7cefc7c caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 6 (by exact @c693499efd46f5699) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c1a86b1e21cb86334 : Rule (edge c817d812d7dc9c0d1) :=
  labelled_rule c817d812d7dc9c0d1 c318e866e782d32cc c91302c306f2abd8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @cee115690383a8ec5) (by decide) (by decide)

def c4e77a49d7739e690 : Rule (edge c46875971478dfab4) :=
  labelled_rule c46875971478dfab4 c4781a4657d72e7b6 c91302c306f2abd8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @cee115690383a8ec5) (by decide) (by decide)

theorem c58890f4cf53591f2 : Universal (edge cb2c7f8e61b663342) 21 :=
  by_window ([c08e37cca8142aa98, cc8130037cff043e2, c839bc17dd74819cf] : List (Rule (edge cb2c7f8e61b663342))).get 21 2 9 (by decide) (by decide)

def cf9daf0d68c369360 : Rule (edge cc9bcb6019eb5174b) :=
  labelled_rule cc9bcb6019eb5174b ccd5a1ccca65f2d36 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cf2209d5905c68dc9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce4e7a3c5815023db : Rule (edge c67c7c4c61cbd6976) :=
  labelled_rule c67c7c4c61cbd6976 cda055a3121f83b94 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 0 (by exact @ce0b8d5c316fb0c19) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c295e185cd7852180 : Universal (edge c5c8f95997cc36621) 16 :=
  by_window ([ca31ec90fdb445bab, c19f4122709c59277, c168f52349faafab9] : List (Rule (edge c5c8f95997cc36621))).get 16 3 5 (by decide) (by decide)

theorem c04f82f9e776165fa : Universal (edge cc9815b31d8ea0411) 18 :=
  by_window ([c077aff89bac7b986, c9e55ac8c815a2388, c22976726ada2e508] : List (Rule (edge cc9815b31d8ea0411))).get 18 5 0 (by decide) (by decide)

theorem c348548882cf4375c : Universal (edge caaefdb9ed5563c3a) 13 :=
  by_window ([c26b3931d9630aacf, cbcf40fb29eb9df8f] : List (Rule (edge caaefdb9ed5563c3a))).get 13 1 5 (by decide) (by decide)

def c383a7566ed296bdc : Rule (edge c48dce467bc428bae) :=
  labelled_rule c48dce467bc428bae c506505ea77394bb5 cce9fc33ae08b6d89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c35856dd17c02c4ee) (by decide) (by decide)

def c6450cfac8c3d7341 : Rule (edge cf2756059c80710c7) :=
  labelled_rule cf2756059c80710c7 c506505ea77394bb5 c4b1a83c9ced6783c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c6162d9358d720fad) (by decide) (by decide)

def c6ac4f8430ec42843 : Rule (edge c0829eaa691e841b8) :=
  labelled_rule c0829eaa691e841b8 c506505ea77394bb5 c772aaacbc81d4a24 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c0301270fd6df445b) (by decide) (by decide)

def c7d710849c2723790 : Rule (edge cbffe651c65305c80) :=
  labelled_rule cbffe651c65305c80 c506505ea77394bb5 c5b5a8ab4d95d9a7e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c45354c6239431db5) (by decide) (by decide)

def c34498c5fe9449767 : Rule (edge c63a7a7fe04763530) :=
  labelled_rule c63a7a7fe04763530 c506505ea77394bb5 ce54a921344f0956e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cda33626ede682eaa) (by decide) (by decide)

def ca9beb1d1487bcf41 : Rule (edge c5a1bdab3c000badf) :=
  labelled_rule c5a1bdab3c000badf c506505ea77394bb5 cd5cdddcb3881b3d1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cfeb20d47ade9dc2c) (by decide) (by decide)

def c8d495b5abc85f805 : Rule (edge c47d7fbb75a0e591c) :=
  labelled_rule c47d7fbb75a0e591c c506505ea77394bb5 c6d03c6083c6bb9b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ccb48dff5183614d4) (by decide) (by decide)

def cc3b907a2458b75f8 : Rule (edge ce28eed2a9cb5abec) :=
  labelled_rule ce28eed2a9cb5abec caa5c116cf1471929 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c88b5ad5e0bee9c23) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c157d24a3bfad5c91 : Universal (edge cbab7a63602038363) 23 :=
  by_window ([c07af64d27d970311, c46493c11ececc203] : List (Rule (edge cbab7a63602038363))).get 23 0 10 (by decide) (by decide)

def cbbe60a6a05fe5d6e : Rule (edge c0180fcdb6ed7c552) :=
  labelled_rule c0180fcdb6ed7c552 c506505ea77394bb5 cba30828a2a1cddbd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cd5d8fc92a65d0b4b) (by decide) (by decide)

theorem ce9705aebacc5df26 : Universal (edge cf23fa378f645d081) 41 :=
  PortOrder.by_crossing ([c2f1a005137b1c842] : List (Rule (edge cf23fa378f645d081))).get ([c098e49f4e84f8a76] : List (PortOrder.Rule (edge cf23fa378f645d081))).get 41 20 (by decide) (by decide) (by decide)

def c5ca529dc14dc0e34 : Rule (edge c247b355a39334604) :=
  labelled_rule c247b355a39334604 c506505ea77394bb5 cb1257d9db8cba6c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cd0241721d8c9eccc) (by decide) (by decide)

def c9b579dbc575f5c90 : Rule (edge c5ec20cd77f955ddf) :=
  labelled_rule c5ec20cd77f955ddf c506505ea77394bb5 c2d48f1dd849f2c61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ca185a127dece8a6d) (by decide) (by decide)

def c1efcc027590c5347 : Rule (edge c8cd944132c1627ab) :=
  labelled_rule c8cd944132c1627ab c506505ea77394bb5 c5db323279c0ce1f7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5e201cf1e0fe23d0) (by decide) (by decide)

def cd86a6e906671e39e : Rule (edge c8152fc31e54a6fcc) :=
  labelled_rule c8152fc31e54a6fcc cf959a6dd2141cfcc c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cad354c9d8c78eff3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb10c677538d47a0d : Universal (edge cfc51e6dbb96ac35c) 22 :=
  by_window ([c7a761105a0e07ef8, ccf173e0f60f37eb0] : List (Rule (edge cfc51e6dbb96ac35c))).get 22 0 10 (by decide) (by decide)

theorem cd69bb3436dd08cab : Universal (edge ced4cdc018164c5d4) 18 :=
  combine_pieces ced4cdc018164c5d4 c7e19e72c8d6b7248 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @c4ea2f542128a7e6d) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c031aa37d6bd08021 : Rule (edge c01c3a1b0a1d2bc1f) :=
  labelled_rule c01c3a1b0a1d2bc1f c8fc51f7eb37c7936 c00a2653db0e0c35a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c70e32203729438c5) (by decide) (by decide)

theorem ce110ea31484fc620 : Universal (edge c2f04a5a315b43cc7) 19 :=
  combine_pieces c2f04a5a315b43cc7 c8e57e401bad156fd cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @c97dbccaf6a9a66b7) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cdd902d34f584ae4c : Universal (edge c06529d8b9ed37082) 20 :=
  combine_pieces c06529d8b9ed37082 ce444709b7c3e3314 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c6a9cbf010e0d9e2e) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def c6966d6cd8dadf9ac : Rule (edge c4539a163751a2e67) :=
  labelled_rule c4539a163751a2e67 c57fd6dc087e5c9ce c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c8b0ab1ee2008921f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc40b86c3ed886ec4 : Universal (edge c4a5bd0a4b2d81358) 22 :=
  by_window ([c73c641e68b666d99, cc6c8b07011eaf722] : List (Rule (edge c4a5bd0a4b2d81358))).get 22 0 10 (by decide) (by decide)

theorem c73188e8e32277bef : Universal (edge c1aaa574b100dfde7) 20 :=
  by_window ([c0f27d0a7f504a811, c295f548e9da1dbcb] : List (Rule (edge c1aaa574b100dfde7))).get 20 0 10 (by decide) (by decide)

def c37e2a50cb408d528 : Rule (edge c39027cf16df119e4) :=
  labelled_rule c39027cf16df119e4 c506505ea77394bb5 c1f0e6af6dbd0dd4a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ce7def6da52771ab3) (by decide) (by decide)

def c804a962e1be8e9aa : Rule (edge c09b78061c4cef287) :=
  labelled_rule c09b78061c4cef287 c506505ea77394bb5 ccc78b54251b70233 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ca7abb18044b497ad) (by decide) (by decide)

def c99decd341a6c3e84 : Rule (edge c7020a41d88e61879) :=
  labelled_rule c7020a41d88e61879 c506505ea77394bb5 cac5ecb5243dbff8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd452a1d8fcd534f3) (by decide) (by decide)

def c0be71e4b96b3854b : Rule (edge cc1281ab4dce7335b) :=
  labelled_rule cc1281ab4dce7335b c506505ea77394bb5 c57315306d3e8ee5f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cf3d377502e94f1ec) (by decide) (by decide)

def c7df9378b10a6713a : Rule (edge c178e71ce8e22c7c4) :=
  labelled_rule c178e71ce8e22c7c4 c506505ea77394bb5 cbb7dde75cbecc67b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ccf9dab16083191e4) (by decide) (by decide)

def c4489a3f06f30892c : Rule (edge c73b27422acd842cb) :=
  labelled_rule c73b27422acd842cb c506505ea77394bb5 c4f25b45af7f2e324 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c7b47fd1c8c555be9) (by decide) (by decide)

def c76dc92585416add8 : Rule (edge ce7ec99ac8c66809b) :=
  labelled_rule ce7ec99ac8c66809b ccca139bfec827a0c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c408b62ed8b1894e3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2d5dbaef79b39fdd : Universal (edge c5e174cefc3211edc) 23 :=
  by_window ([c63e1020106438bf8, ca1109ea5d6ddbde2] : List (Rule (edge c5e174cefc3211edc))).get 23 0 11 (by decide) (by decide)

theorem cbb5f9e19c4a9b623 : Universal (edge c482a70ba389e1cb6) 39 :=
  PortOrder.by_crossing ([c6e4340e7bab5f298] : List (Rule (edge c482a70ba389e1cb6))).get ([c232a32db9d40c3f2] : List (PortOrder.Rule (edge c482a70ba389e1cb6))).get 39 19 (by decide) (by decide) (by decide)

def c1547f0efca3d85e7 : Rule (edge c29edca31e17ffc2e) :=
  labelled_rule c29edca31e17ffc2e c506505ea77394bb5 ce09e0b022718ba61 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c00e020ac88516f8e) (by decide) (by decide)

def c77c24fd9f5f67acc : Rule (edge c7f68ed8236f56581) :=
  labelled_rule c7f68ed8236f56581 c506505ea77394bb5 c8da34c7d60780acd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c214db545e26ea6a2) (by decide) (by decide)

def ce47854bfdf763d18 : Rule (edge cddd47468db4c3b6b) :=
  labelled_rule cddd47468db4c3b6b c506505ea77394bb5 c4c5880814de7ca63 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c374b874fa14b1e67) (by decide) (by decide)

def c43031f3e3bdd591a : Rule (edge ca71549c8bfb1427e) :=
  labelled_rule ca71549c8bfb1427e c00f0c65070fd4f00 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cab3d737efce39b95) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c54a634628160f1cd : Universal (edge c667368ed80aa54a2) 22 :=
  by_window ([c09eb0fe4f449a30f, c830fe4b4d7afdee6] : List (Rule (edge c667368ed80aa54a2))).get 22 0 11 (by decide) (by decide)

theorem cf83ce0526fe0ecc4 : Universal (edge ccad21947ea1795ce) 19 :=
  combine_pieces ccad21947ea1795ce c8e57e401bad156fd c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @c97dbccaf6a9a66b7) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem cec560dd3573e1f2e : Universal (edge cc66f7970e28f46d2) 20 :=
  combine_pieces cc66f7970e28f46d2 ce444709b7c3e3314 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c6a9cbf010e0d9e2e) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c4e4f9150d6596ff7 : Rule (edge c446ca70666ce9443) :=
  labelled_rule c446ca70666ce9443 c506505ea77394bb5 c801f4afe09c78355 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c37f03797fb681c01) (by decide) (by decide)

def ce1ea9daecc91451a : Rule (edge cce8b9326f73ebb54) :=
  labelled_rule cce8b9326f73ebb54 c506505ea77394bb5 c23a5a2666c3f5d16 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c6748fb1ef6ddf035) (by decide) (by decide)

def c90d945ad76359e42 : Rule (edge c3fe2389354a2501e) :=
  labelled_rule c3fe2389354a2501e c506505ea77394bb5 c1d477f50f1be9a26 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c51fc3d8f9bd999ec) (by decide) (by decide)

def c5154e42cb2f9515b : Rule (edge c3fe2389354a2501e) :=
  labelled_rule c3fe2389354a2501e c383e005e8275dc53 c4309eb68c944f112 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cf0dde4db00570c81) (by exact @c45bec61bbd09277b) (by decide) (by decide)

def c4f2a1a0c8263ad91 : Rule (edge cac03cb074ef57c62) :=
  labelled_rule cac03cb074ef57c62 c506505ea77394bb5 cfc0747570334672e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c6aeb136f6da48d18) (by decide) (by decide)

def ca20497171ab2af02 : Rule (edge cbf86097364660359) :=
  labelled_rule cbf86097364660359 c506505ea77394bb5 cc2c1611fea61bc66 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c374b5123ca4e6bd9) (by decide) (by decide)

def cb663bfac695fc9dd : Rule (edge c9e3a3ed4fc9a848a) :=
  labelled_rule c9e3a3ed4fc9a848a c506505ea77394bb5 c9f07b217bc2fa806 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c02dcbb772f3c7217) (by decide) (by decide)

def cd92b56108fa32ea6 : Rule (edge c1da13ad7749ce3a3) :=
  labelled_rule c1da13ad7749ce3a3 c506505ea77394bb5 cf9be45cac70285db ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5eb553a3ec5c8cd7) (by decide) (by decide)

def c53231b0de102e65c : Rule (edge c463611812f963506) :=
  labelled_rule c463611812f963506 c506505ea77394bb5 c93d8759376442d3d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cacfb3a56dfd71ec2) (by decide) (by decide)

def ca5c3ba65e72135eb : Rule (edge c29522abef58e09c2) :=
  labelled_rule c29522abef58e09c2 c506505ea77394bb5 c4c3a9e5f4de34ad1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ccb27c29a7747f075) (by decide) (by decide)

theorem cb382de7ef0cd0e61 : Universal (edge cdb6375898a05e28d) 16 :=
  by_window ([c737b7c4883e7b07a, cad3461501b10718b] : List (Rule (edge cdb6375898a05e28d))).get 16 0 8 (by decide) (by decide)

theorem c7495732ec9dc53bb : Universal (edge c0658b5627471f947) 33 :=
  PortOrder.by_crossing ([c26d9bb0999d9296b] : List (Rule (edge c0658b5627471f947))).get ([c25bed5f472ed3249] : List (PortOrder.Rule (edge c0658b5627471f947))).get 33 16 (by decide) (by decide) (by decide)

theorem c736f1ca5dbbddeee : Universal (edge c0791b272b8afeed3) 35 :=
  PortOrder.by_crossing ([c1caa33b144743297] : List (Rule (edge c0791b272b8afeed3))).get ([c8d8e4134fdf99830] : List (PortOrder.Rule (edge c0791b272b8afeed3))).get 35 17 (by decide) (by decide) (by decide)

def c20a079cfdb509b71 : Rule (edge cc4001978e34f18dd) :=
  labelled_rule cc4001978e34f18dd c3d3ea2b1e5cf9ba0 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c9bcf3ea589fa3f9a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cec20f41c3327a7d1 : Universal (edge cc474fad04253c4fe) 16 :=
  by_window ([cbb348b7ed22b4330, c0f21754e977947cd] : List (Rule (edge cc474fad04253c4fe))).get 16 0 8 (by decide) (by decide)

theorem c7435d24a7295a265 : Universal (edge ce5142f439398e627) 33 :=
  PortOrder.by_crossing ([c3003c8abe879f2ef] : List (Rule (edge ce5142f439398e627))).get ([c915da7d342100698] : List (PortOrder.Rule (edge ce5142f439398e627))).get 33 16 (by decide) (by decide) (by decide)

theorem cdc694adaba1bc926 : Universal (edge c02c67f28eb51499f) 35 :=
  PortOrder.by_crossing ([caecd4b8d3b87895e] : List (Rule (edge c02c67f28eb51499f))).get ([c84b4c49a78ff6fca] : List (PortOrder.Rule (edge c02c67f28eb51499f))).get 35 17 (by decide) (by decide) (by decide)

theorem c3363e54cccaaf24d : Universal (edge c6bccf61843999a6a) 33 :=
  PortOrder.by_crossing ([ccf1094d68cb8a4c8] : List (Rule (edge c6bccf61843999a6a))).get ([c2e4afad596a4f6e4] : List (PortOrder.Rule (edge c6bccf61843999a6a))).get 33 16 (by decide) (by decide) (by decide)

theorem c23ff027fd0fc091a : Universal (edge ce29b1ce69f361975) 40 :=
  by_window ([c777ffb53d1b8f136, c0f9e420d36363d2b] : List (Rule (edge ce29b1ce69f361975))).get 40 0 20 (by decide) (by decide)

theorem ce4ff1e3c085a9a49 : Universal (edge cc3b54071c4477cf9) 42 :=
  by_window ([cd9204c60651872f1, c79f41200050e757b] : List (Rule (edge cc3b54071c4477cf9))).get 42 0 20 (by decide) (by decide)

theorem c55c77a9226946237 : Universal (edge c8cffa0d77d51c1d6) 18 :=
  combine_pieces c8cffa0d77d51c1d6 c91b367358a3b80f4 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c9f664c066aba7b4b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c76114a25501f1314 : Rule (edge c8fcb97eddc4804ef) :=
  labelled_rule c8fcb97eddc4804ef c506505ea77394bb5 c80e2b7cd0aaf03bc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c03d7d814a2542ae3) (by decide) (by decide)

def cc67755fc9bc0faf8 : Rule (edge c5ea27d485351941d) :=
  labelled_rule c5ea27d485351941d c506505ea77394bb5 c166caf9aabb4161d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c04efed5d47f26464) (by decide) (by decide)

def c606d05e7c95ad2df : Rule (edge c4ebc20a1bb261d4b) :=
  labelled_rule c4ebc20a1bb261d4b c506505ea77394bb5 c45435838b452b316 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ce73e0df08d39629f) (by decide) (by decide)

def ccfdea94863da0018 : Rule (edge c7a7fcf4b5004c588) :=
  labelled_rule c7a7fcf4b5004c588 c97243c089f87a6cc c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c24ec8660bc9901ee) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce4b92623c90117c4 : Universal (edge c2c6b5299d62ce22e) 24 :=
  by_window ([c12968a2b681547be, c3d8b616264e39907] : List (Rule (edge c2c6b5299d62ce22e))).get 24 0 12 (by decide) (by decide)

theorem cb7516a96641cbe21 : Universal (edge c02b32a64bd0c1aa9) 41 :=
  PortOrder.by_crossing ([ca8ff6e9040b20b27] : List (Rule (edge c02b32a64bd0c1aa9))).get ([c8b8a1e05e66d185e] : List (PortOrder.Rule (edge c02b32a64bd0c1aa9))).get 41 20 (by decide) (by decide) (by decide)

def c7bde6280ea506b64 : Rule (edge cabbaf58c32b4d76e) :=
  labelled_rule cabbaf58c32b4d76e c7fa53f236abaec56 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c7ea7f7ff7d9ed187) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdf4051e2ffaa57a6 : Universal (edge cafaecc383201d927) 20 :=
  ScoreSeed.by_scores ([c8beb98cc8009f280, c19d2f3121020c4e6] : List (Rule (edge cafaecc383201d927))).get 20 7 11 (by decide) (PortOrder.turn_middle (D:=edge cafaecc383201d927) (E:=edge c8ccb7f96ddbcb60a) (by decide) cc45b6bfd81f4ae98 (by decide))

theorem c4603326e75ee281f : Universal (edge c4b9640dc9fe1193a) 22 :=
  ScoreSeed.by_scores ([c356f24093326a1af, c7e5370974d5e8321, ce6169ea3517a22bf] : List (Rule (edge c4b9640dc9fe1193a))).get 22 7 11 (by decide) (PortOrder.turn_middle (D:=edge c4b9640dc9fe1193a) (E:=edge c8ee08b58bbcde1bc) (by decide) cc877efb0291bcd18 (by decide))

def c8122a03503f33e9b : Rule (edge c02a91e5599c1292b) :=
  labelled_rule c02a91e5599c1292b cd94994eb4a517620 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @cc10890a5779135c0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc50977fea5d70e0c : Universal (edge c0e01746bd7359f62) 24 :=
  by_window ([cb757cceb90125dc7, c8b2cee6854e27d89] : List (Rule (edge c0e01746bd7359f62))).get 24 0 12 (by decide) (by decide)

theorem c8042e22990262ce2 : Universal (edge c7ed18f262bb4b2bd) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7ed18f262bb4b2bd))).get ([c385e3c4a577f198f] : List (PortOrder.Rule (edge c7ed18f262bb4b2bd))).get 34 17 (by decide) (by decide) (by decide)

theorem c9850e9e817bcc86a : Universal (edge cf4461e82c1791da7) 22 :=
  ScoreSeed.by_scores ([c03b40d2e080d9cd9, ce433806af3e5f57b, cf9fb05d4c0a3e97c] : List (Rule (edge cf4461e82c1791da7))).get 22 6 11 (by decide) c1753476df02bab55

def c695e32f299115dcb : Rule (edge c1e711aa4f8632698) :=
  labelled_rule c1e711aa4f8632698 cc5e6d5a8496cfbcf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c7f990d0adc03673f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def caabbea0091e63848 : Rule (edge c3f0ef14818b3e1b9) :=
  labelled_rule c3f0ef14818b3e1b9 ca98f73fe86eda3c2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @c3b7eb23a851e1642) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cced1f74a76c56ac8 : Rule (edge c8607c72861179502) :=
  labelled_rule c8607c72861179502 c58a0d8d3828345d8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c615030b92bd6ff0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c26a15e756858adac : Universal (edge ceca171e62d288079) 22 :=
  ScoreSeed.by_scores ([cae339fefb0fd65a8, c2fa8927497ad2289, c6f394392824432f0] : List (Rule (edge ceca171e62d288079))).get 22 6 11 (by decide) c357c6819ea570093

theorem cb546f01610b1fe23 : Universal (edge ccb81712efeb11758) 38 :=
  by_window ([c6983c9bb74244032, cde41e7ac3e027744] : List (Rule (edge ccb81712efeb11758))).get 38 0 19 (by decide) (by decide)

theorem cba311f53bf51e5e8 : Universal (edge ccd86d1af521803a5) 40 :=
  by_window ([c56d29407440640bd, cae1237d589f14881] : List (Rule (edge ccd86d1af521803a5))).get 40 0 19 (by decide) (by decide)

theorem c8a6dae863020709d : Universal (edge ca1ac06c79c3314fb) 42 :=
  by_window ([c607673e3f5962ab7, c129252a2435dacd3] : List (Rule (edge ca1ac06c79c3314fb))).get 42 0 19 (by decide) (by decide)

def ca267b9cfed794982 : Rule (edge c15908ae6848d2539) :=
  labelled_rule c15908ae6848d2539 c506505ea77394bb5 c0c99d5c811e5152c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ca17e229e425d91aa) (by decide) (by decide)

def caea97a684efbc22e : Rule (edge c2a275066a0bc31f9) :=
  labelled_rule c2a275066a0bc31f9 c506505ea77394bb5 c9a1f75ecbd4f56d6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cb98b5b629e748314) (by decide) (by decide)

def c61dbaee5a2f3395e : Rule (edge c4793e191b54b1fbd) :=
  labelled_rule c4793e191b54b1fbd c506505ea77394bb5 c5d3ba89352572986 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cbf5fba94eafac61c) (by decide) (by decide)

def cb0619b93596b2a8f : Rule (edge ccaf4843d8cecaca7) :=
  labelled_rule ccaf4843d8cecaca7 c506505ea77394bb5 c116d33ee3c03223b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c013f5385c372c329) (by decide) (by decide)

theorem cba7a694662fc1e63 : Universal (edge c4fc9adaad0428f7b) 21 :=
  LeafCertificates.relabel c4fc9adaad0428f7b c3d3ea2b1e5cf9ba0 ([8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @c9bcf3ea589fa3f9a) (by decide)

theorem c4bebd1a9dc3dc7f1 : Universal (edge c1b32239e44fba68c) 39 :=
  PortOrder.by_crossing ([c5eb236862d175ccc] : List (Rule (edge c1b32239e44fba68c))).get ([c677f94fe2cf89d3f] : List (PortOrder.Rule (edge c1b32239e44fba68c))).get 39 19 (by decide) (by decide) (by decide)

theorem cf87bad41bfe69705 : Universal (edge ca6cd073026af7ccb) 41 :=
  PortOrder.by_crossing ([c77a6a7e9a86b2d86] : List (Rule (edge ca6cd073026af7ccb))).get ([c702bce5466168715] : List (PortOrder.Rule (edge ca6cd073026af7ccb))).get 41 20 (by decide) (by decide) (by decide)

def cf5d0a189ed7d774e : Rule (edge c1914b8d39b66de7f) :=
  labelled_rule c1914b8d39b66de7f c506505ea77394bb5 c9f8f1c2f79546527 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ccbe9d913ee944338) (by decide) (by decide)

def c04da2a7ce7c3428c : Rule (edge cff1bf9da3d511108) :=
  labelled_rule cff1bf9da3d511108 c506505ea77394bb5 c530b48084f5a5033 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c009e5ad6f45d8513) (by decide) (by decide)

def c0819731155c3f7d7 : Rule (edge cd40e23f9516ffa10) :=
  labelled_rule cd40e23f9516ffa10 c506505ea77394bb5 c8895627912d3af9c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c919d0b5209cdd0e0) (by decide) (by decide)

def cebbf396dc7775bd9 : Rule (edge cbcba2a233b10ec71) :=
  labelled_rule cbcba2a233b10ec71 cbb8625329412e70b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c1a9f87d1932430de) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccdf6655d7e84f8df : Universal (edge ce9bae1ca547660d6) 39 :=
  PortOrder.by_crossing ([c4d57b1e99de531e4] : List (Rule (edge ce9bae1ca547660d6))).get ([c420b141f99a7f5ea] : List (PortOrder.Rule (edge ce9bae1ca547660d6))).get 39 19 (by decide) (by decide) (by decide)

def c0423af6df2a3b404 : Rule (edge c7b55bc0fca1fa00e) :=
  labelled_rule c7b55bc0fca1fa00e c506505ea77394bb5 c33e0e86501bace03 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c22ab93d9f893df4b) (by decide) (by decide)

theorem cdb77615468521dfb : Universal (edge c6a92c7c1f4829b7d) 21 :=
  ScoreSeed.by_scores ([cd8ab123c82294ac1, cb1516613d08a17d3, c534650d84b2e341a] : List (Rule (edge c6a92c7c1f4829b7d))).get 21 6 10 (by decide) c9104e3070ba35360

def c03f4e82fda8895c7 : Rule (edge cbc4ecf2b150b1c1a) :=
  labelled_rule cbc4ecf2b150b1c1a cdd6effe5d5f501db c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @ce155e5bc60c15a51) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0ecc4f470963e8b1 : Universal (edge c315a8b6b41549999) 22 :=
  by_window ([c750a4d83653d5ed6, c568fafbb0c5722b1] : List (Rule (edge c315a8b6b41549999))).get 22 0 11 (by decide) (by decide)

def c5999aa0b8dbb34ed : Rule (edge cf13aedc6a4379da7) :=
  labelled_rule cf13aedc6a4379da7 cc04010996db5219f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cdb51c52e2aab4bb1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cef2c02075278c2b7 : Rule (edge cccd184d235d4079b) :=
  labelled_rule cccd184d235d4079b c506505ea77394bb5 c6446de05d2c67f02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ccbcac11fe1bc91e6) (by decide) (by decide)

theorem ccb111e7ddbb51b12 : Universal (edge ca61e215a6fbca37d) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca61e215a6fbca37d))).get ([c0a9fdb04abffc9e8] : List (PortOrder.Rule (edge ca61e215a6fbca37d))).get 26 13 (by decide) (by decide) (by decide)

def c0998664f02ce13f1 : Rule (edge c9b68136547c7ff2f) :=
  labelled_rule c9b68136547c7ff2f c506505ea77394bb5 cc59d735b32b75a8d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ca96e6923c4e3bb1f) (by decide) (by decide)

def ce84a756a44a9b9e4 : Rule (edge cea65d2558dcf7ba4) :=
  labelled_rule cea65d2558dcf7ba4 c506505ea77394bb5 c478d4899ec73ea13 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c94bc579520a7c758) (by decide) (by decide)

theorem c0b5d69b779190fb8 : Universal (edge c18480907fdbc23d3) 17 :=
  by_window ([ccbf0db333ad36d87, c9bce89ce5722ffe9] : List (Rule (edge c18480907fdbc23d3))).get 17 0 8 (by decide) (by decide)

def c1b21c22952be6a6d : Rule (edge c5053912c1bbf2348) :=
  labelled_rule c5053912c1bbf2348 c506505ea77394bb5 c47ff515fca6334f8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c60efbf14166dfcf1) (by decide) (by decide)

def c8d06a81a2192aecf : Rule (edge c9f8bb8a6ad7e0255) :=
  labelled_rule c9f8bb8a6ad7e0255 c506505ea77394bb5 c7f91bc12983fa425 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf3f7e8865473d307) (by decide) (by decide)

def c057fe75b2d3f19d1 : Rule (edge cac45880fc3c23984) :=
  labelled_rule cac45880fc3c23984 c506505ea77394bb5 ce0ab91d6563e7697 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8c34180a086d27f5) (by decide) (by decide)

def cb1dee4e7bbab4d39 : Rule (edge c2a9adb746aed30a8) :=
  labelled_rule c2a9adb746aed30a8 c506505ea77394bb5 c500b3f8a73c04168 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c955f8316deb6d200) (by decide) (by decide)

def c3f5a3e61d85212d5 : Rule (edge cbee1a405e117582f) :=
  labelled_rule cbee1a405e117582f c506505ea77394bb5 cfecbe01aa2227ec2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ccaf3233bdebe332a) (by decide) (by decide)

def cc7ebcc8d4451b30f : Rule (edge ccb9016a822db0161) :=
  labelled_rule ccb9016a822db0161 c506505ea77394bb5 c925b130eeb818249 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1914d1c2e22ca074) (by decide) (by decide)

def c27812c7cae3a37c4 : Rule (edge c9e7ee66bff672d8e) :=
  labelled_rule c9e7ee66bff672d8e c506505ea77394bb5 c0945f260d713f675 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c67773c16cdf5c195) (by decide) (by decide)

theorem c2542bfbff081a07f : Universal (edge c1dc981a3aee95fff) 18 :=
  by_window ([c615c3c2af3351b93, c9d388dc9c39c501f, c91a835f0916137d5] : List (Rule (edge c1dc981a3aee95fff))).get 18 0 8 (by decide) (by decide)

theorem c036914994aa2c703 : Universal (edge c62044e340c244226) 20 :=
  by_window ([cde8e3eecb12f8a74, cea93cbcf6aec31e4, cc2a63c26dd36cf57] : List (Rule (edge c62044e340c244226))).get 20 0 8 (by decide) (by decide)

noncomputable def ce3ba6bbcfe44d83a : PortOrder.Rule (edge cdbe89750401a784c) :=
  PortOrder.labelled cdbe89750401a784c (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cdaf4b9ff25eb3231 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 cdaf4b9ff25eb3231 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c839778c1b27fad52) (by exact @c7227043c9b76d235))
    c134c0d1015f4debc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdbe89750401a784c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 cdaf4b9ff25eb3231 c506505ea77394bb5) p)) (c134c0d1015f4debc e.1) (c134c0d1015f4debc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbd632aee78718a7f : Universal (edge c4fe42e90316450ae) 17 :=
  LeafCertificates.relabel c4fe42e90316450ae cdaf4b9ff25eb3231 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c839778c1b27fad52) (by decide)

theorem ce96e7869a06a6030 : Universal (edge c70cad6effaeaa9de) 39 :=
  PortOrder.by_crossing ([c9f66917a4256ffbb] : List (Rule (edge c70cad6effaeaa9de))).get ([c1fac44a08444a52f] : List (PortOrder.Rule (edge c70cad6effaeaa9de))).get 39 19 (by decide) (by decide) (by decide)

theorem c97208fce7e3f1329 : Universal (edge c3d3316b825d3e44c) 41 :=
  PortOrder.by_crossing ([cb69c7fe8c4968f87] : List (Rule (edge c3d3316b825d3e44c))).get ([c086f1475d3cae617] : List (PortOrder.Rule (edge c3d3316b825d3e44c))).get 41 20 (by decide) (by decide) (by decide)

def c9dcefc1514b15941 : Rule (edge c255b5dbb99346542) :=
  labelled_rule c255b5dbb99346542 c506505ea77394bb5 c24dd51e5d4e83536 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c8cf5a08d7470ce10) (by decide) (by decide)

def c8dbec60f7232e290 : Rule (edge c4a4069dd9142a24c) :=
  labelled_rule c4a4069dd9142a24c c506505ea77394bb5 c664d74c175dbfda9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c786cb43c78d65771) (by decide) (by decide)

noncomputable def c8d83b1e123dc55a1 : PortOrder.Rule (edge ca9849b6c675df3e1) :=
  PortOrder.labelled ca9849b6c675df3e1 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c65f1e003a3db8553 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c65f1e003a3db8553 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c2af0621e6846043d) (by exact @c7227043c9b76d235))
    c134c0d1015f4debc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca9849b6c675df3e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c65f1e003a3db8553 c506505ea77394bb5) p)) (c134c0d1015f4debc e.1) (c134c0d1015f4debc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c0f64ac4b6b143387 : Universal (edge c92d8f92f6ae621e3) 17 :=
  LeafCertificates.relabel c92d8f92f6ae621e3 c65f1e003a3db8553 ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @c2af0621e6846043d) (by decide)

theorem c154d47f275378f5d : Universal (edge c45e948a770c1d2f0) 39 :=
  PortOrder.by_crossing ([cd397e8d08b0b2a9d] : List (Rule (edge c45e948a770c1d2f0))).get ([c1a402407c2c63d49] : List (PortOrder.Rule (edge c45e948a770c1d2f0))).get 39 19 (by decide) (by decide) (by decide)

theorem c9fb9e774e4d4a84e : Universal (edge c9bbb3bd48418958c) 18 :=
  by_window ([c9d1f8b91893fc7e9, cdee0edde263bbe74] : List (Rule (edge c9bbb3bd48418958c))).get 18 0 9 (by decide) (by decide)

theorem c9b7d9578a7f10917 : Universal (edge c18ea845f7d8ce271) 20 :=
  by_window ([cef9e2dddba7b91bc, c9b619c1fa9875660] : List (Rule (edge c18ea845f7d8ce271))).get 20 0 9 (by decide) (by decide)

noncomputable def c64a2308af900e82d : PortOrder.Rule (edge c5448a728d3906c38) :=
  PortOrder.labelled c5448a728d3906c38 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c42470a374f8bb1bd c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c42470a374f8bb1bd c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @ce0f28de9ff55a3c0) (by exact @c7227043c9b76d235))
    c134c0d1015f4debc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5448a728d3906c38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c42470a374f8bb1bd c506505ea77394bb5) p)) (c134c0d1015f4debc e.1) (c134c0d1015f4debc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cfe15274fec0336ac : Universal (edge c9f8188f5f466ae36) 17 :=
  LeafCertificates.relabel c9f8188f5f466ae36 c42470a374f8bb1bd ([3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get false (by decide) (by decide) (by exact @ce0f28de9ff55a3c0) (by decide)

theorem cb1634b8904c6cc4b : Universal (edge cd0eec0b956fd8efd) 20 :=
  by_window ([cda2b6774364cf923, cfa33a21a0dd7b984] : List (Rule (edge cd0eec0b956fd8efd))).get 20 0 10 (by decide) (by decide)

theorem c6fed1aefa2f2d01f : Universal (edge cdbad7964d0951daf) 24 :=
  by_window ([cae5f16a70ea315e2, c5400fd743df701df] : List (Rule (edge cdbad7964d0951daf))).get 24 0 8 (by decide) (by decide)

def cfbc8981fb789e592 : Rule (edge c3fb6a5fad91d3a9d) :=
  labelled_rule c3fb6a5fad91d3a9d c506505ea77394bb5 c0455c42a06940b6c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cc6a8d3d9d43d13f9) (by decide) (by decide)

def c9b992dfc69825215 : Rule (edge c2f67719b800698d0) :=
  labelled_rule c2f67719b800698d0 c506505ea77394bb5 c55f430862aebae1c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c1c967d944b9e6756) (by decide) (by decide)

def c94f11be24523d868 : Rule (edge ce2d80bf951d28acd) :=
  labelled_rule ce2d80bf951d28acd c506505ea77394bb5 cd069785ceff38a32 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cbb98969c69a130c4) (by decide) (by decide)

def c05337da9e506683f : Rule (edge cb02f329a312f80cd) :=
  labelled_rule cb02f329a312f80cd c506505ea77394bb5 c0e0f21684e89e1e5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7ac66f38528a1f61) (by decide) (by decide)

def c910d3184dfcc05f2 : Rule (edge c3866fb14bb56fcd1) :=
  labelled_rule c3866fb14bb56fcd1 c506505ea77394bb5 c6a05f87912ba476a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c2c1b9285b2e269db) (by decide) (by decide)

def c7bff63debfbe0246 : Rule (edge c3866fb14bb56fcd1) :=
  labelled_rule c3866fb14bb56fcd1 c89401fd47e462ac2 cdedd416d164ddea4 ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 13 (by exact @c0e9e4fe92f77a733) (by exact @cb1afc935fbcf5c70) (by decide) (by decide)

def c24159dad641f3394 : Rule (edge c7fb37e8086f254e6) :=
  labelled_rule c7fb37e8086f254e6 c506505ea77394bb5 cdae562db2e485a76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cf93c5435f5704aea) (by decide) (by decide)

def c9abc826da036c264 : Rule (edge cb2a2ca130f544ec8) :=
  labelled_rule cb2a2ca130f544ec8 c23c160a343dda29e cf20bfcf1fdc316ea ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    5 13 (by exact @c3eac7d81e22cfc6b) (by exact @ca313fc806d5661a9) (by decide) (by decide)

theorem c4ea4d45ee2d15463 : Universal (edge cb7d79537a71dd113) 24 :=
  by_window ([ca1de095571b2ad25, c22b29b8427270d6a, c829036fe04baa7eb, ceedfdfd6141b3c8e] : List (Rule (edge cb7d79537a71dd113))).get 24 3 9 (by decide) (by decide)

def c7c48e13e26d6b8e5 : Rule (edge c427f2b3e2d95b0e8) :=
  labelled_rule c427f2b3e2d95b0e8 c333a878e83ea8d96 c0455c42a06940b6c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @cc6a8d3d9d43d13f9) (by decide) (by decide)

theorem c4737bd7c0142acc2 : Universal (edge c94ad71f6e8c1ece8) 26 :=
  by_window ([c6c98aa24e039913f, c346d18372a0deadd] : List (Rule (edge c94ad71f6e8c1ece8))).get 26 0 10 (by decide) (by decide)

def c169a1508b2e51afd : Rule (edge cb07557dc15f181a5) :=
  labelled_rule cb07557dc15f181a5 c23c160a343dda29e c73ba478bfd5bd457 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @cf3f3626029b1c391) (by decide) (by decide)

theorem c3cf40d825bbd66c2 : Universal (edge cbfb7561320a49b1c) 30 :=
  by_window ([c803d910a7af2bcef, c6f4652e0b64b368c] : List (Rule (edge cbfb7561320a49b1c))).get 30 0 13 (by decide) (by decide)

theorem c94bfb3d25f385392 : Universal (edge c32b11e0acf1f62c9) 32 :=
  by_window ([c852477d21b3e6c69, c5fe1948c165acc51] : List (Rule (edge c32b11e0acf1f62c9))).get 32 0 13 (by decide) (by decide)

theorem cdd8bda108191e0a9 : Universal (edge c156335959141815c) 34 :=
  by_window ([cb9eb2e182dce1888, cb56aa4017a9bab17] : List (Rule (edge c156335959141815c))).get 34 0 13 (by decide) (by decide)

theorem c3d115364057b6080 : Universal (edge cde095661d1729f52) 18 :=
  by_window ([c07ebe844d9590145, c5127301cf6e57ef9, c3d65e1e29f0ff25b, c418fe648dc5124fc] : List (Rule (edge cde095661d1729f52))).get 18 7 2 (by decide) (by decide)

def cdc801104bc8cf077 : Rule (edge ca8491d4600c33357) :=
  labelled_rule ca8491d4600c33357 cd25919e99e469777 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 5 (by exact @c0dcfd0c2c1c93182) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cd7b18e0e448f58a6 : Rule (edge c4425b47496b47a1c) :=
  labelled_rule c4425b47496b47a1c cae53a9ab4343d3a0 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    13 5 (by exact @c1ed238924baf3ebf) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cff72a42d269794ff : Rule (edge c2215c5544dec5b99) :=
  labelled_rule c2215c5544dec5b99 c4970ec672f567328 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ())]).get
    17 0 (by exact @c8c31d4b0e42a3e45) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfb787baac11ce2d4 : Rule (edge cb634303044b604c9) :=
  labelled_rule cb634303044b604c9 cca983ecbd6c3b13b c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 5 (by exact @c0a819b868c688dfa) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c09ed68cf6b9e94b4 : Rule (edge cd4805e5ff359b553) :=
  labelled_rule cd4805e5ff359b553 cca983ecbd6c3b13b c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 3 (by exact @c0a819b868c688dfa) (by exact @c23283b870e88006f) (by decide) (by decide)

def cb376ecb301b4fed5 : Rule (edge cf5a7b73e36b17cf4) :=
  labelled_rule cf5a7b73e36b17cf4 cca983ecbd6c3b13b c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @c0a819b868c688dfa) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c45c24992597b0310 : Rule (edge c8e4d28b7fe012362) :=
  labelled_rule c8e4d28b7fe012362 c0676744d245586fb c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 5 (by exact @ca7109a9bde3a6ecc) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cff9c7fd7270fd38a : Rule (edge c8e4d28b7fe012362) :=
  labelled_rule c8e4d28b7fe012362 c3a445040357fef48 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 10, .inl 11, .inl 12]).get
    18 3 (by exact @cfa2cbaa8147dfe7f) (by exact @c23283b870e88006f) (by decide) (by decide)

def ced32646754033d21 : Rule (edge cbf5fe1dd095469af) :=
  labelled_rule cbf5fe1dd095469af c506505ea77394bb5 c17e6b90df7116276 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cf6ed848707e22f19) (by decide) (by decide)

def c4d92453d4cd9918c : Rule (edge c52e69f9f4d98023e) :=
  labelled_rule c52e69f9f4d98023e c4781a4657d72e7b6 c5b75f3d84a4dda32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c0c20cdb82f6c1775) (by decide) (by decide)

def c4f150a3618436207 : Rule (edge c52e69f9f4d98023e) :=
  labelled_rule c52e69f9f4d98023e c506505ea77394bb5 c6c3b824042f3e7ea ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cd9d7849cad1c070a) (by decide) (by decide)

def cc11c06b6c1adaefb : Rule (edge c6c0359ca56061e56) :=
  labelled_rule c6c0359ca56061e56 c7a4e56d4e1a1aab0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c9eca76ee117efd4a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c55032e326da84bf7 : Rule (edge c4de90a82d80b9d72) :=
  labelled_rule c4de90a82d80b9d72 c506505ea77394bb5 c99004f9348fd168a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c4ac2024fb4a7922c) (by decide) (by decide)

theorem c567b62ebf8bbd1ab : Universal (edge c60de26f2761f23b1) 15 :=
  LeafCertificates.relabel c60de26f2761f23b1 c349405e86a050fcc ([0, 5, 6, 7, 1, 2, 3, 4, 8, 9]).get false (by decide) (by decide) (by exact @ca89de2e119d16f00) (by decide)

theorem c55504e17443461a4 : Universal (edge c332f64c01f4969e8) 13 :=
  combine_pieces c332f64c01f4969e8 c6cc13fe3367784de c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inl 7, .inl 8]).get
    13 2 (by exact @c3db41443fba57e99) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def cb2747df1657c0c4c : Rule (edge c33a35e3c4582faf6) :=
  labelled_rule c33a35e3c4582faf6 c23c160a343dda29e c5b75f3d84a4dda32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 14 (by exact @c3eac7d81e22cfc6b) (by exact @c0c20cdb82f6c1775) (by decide) (by decide)

def c414de933fdd31611 : Rule (edge cce166bf101165298) :=
  labelled_rule cce166bf101165298 c506505ea77394bb5 c5b75f3d84a4dda32 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c0c20cdb82f6c1775) (by decide) (by decide)

def c8d1fbb23f550c423 : Rule (edge ca8247a09ef3a801e) :=
  labelled_rule ca8247a09ef3a801e c333a878e83ea8d96 c41c7d4b93892be70 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11)]).get
    3 15 (by exact @c23283b870e88006f) (by exact @c1796d2d6ef14c6e8) (by decide) (by decide)

def cd1240af4576a7664 : Rule (edge cb77767c03f3cefa3) :=
  labelled_rule cb77767c03f3cefa3 c4781a4657d72e7b6 cdde744e918143bc0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c181fe02e6ffce342) (by decide) (by decide)

theorem cbae2c3b9e2547a96 : Universal (edge cc4fa8f2c15883cef) 14 :=
  by_window ([c9d5528df45cec0a8, c6fa66ff9308d467a, cab5317fd99f21449] : List (Rule (edge cc4fa8f2c15883cef))).get 14 0 7 (by decide) (by decide)

def ce46aeb279d922009 : Rule (edge c8d0a01e8901744be) :=
  labelled_rule c8d0a01e8901744be ca92b1d4a2158a6ea c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    18 0 (by exact @cd5bf776f45947394) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfe09da9928388300 : Universal (edge c1d88ac5683c4e104) 20 :=
  combine_pieces c1d88ac5683c4e104 cff12728bfa6cff1c c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 3 (by exact @c050d02a0c1eb0e21) (by exact @c23283b870e88006f) (by decide) (by decide)

def c11beb678489faf36 : Rule (edge ce493616a96b7eb99) :=
  labelled_rule ce493616a96b7eb99 c4e08bafaf9d90904 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    22 0 (by exact @c3a46b4fb6271ddc5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf60a4a283d902f49 : Universal (edge cdb6889cc19284093) 24 :=
  ScoreSeed.by_scores ([c850060657ae587d2, cb67e4ac7558aab6b, c9673d02be085f283] : List (Rule (edge cdb6889cc19284093))).get 24 10 12 (by decide) c5badb4d33bb46234

theorem c811934880ed09c18 : Universal (edge cf29c9f504ccaac2f) 19 :=
  PortOrder.by_crossing ([cb968e93f38d855fd, c0bf71a7c4c55abde, c694941aa2550d69b] : List (Rule (edge cf29c9f504ccaac2f))).get ([c3ede566ebe9e550a, cfa2521ada431cd38] : List (PortOrder.Rule (edge cf29c9f504ccaac2f))).get 19 9 (by decide) (by decide) (by decide)

theorem c68d11df2b2d6357e : Universal (edge ce8f428be4f3b7194) 21 :=
  PortOrder.by_crossing ([c540c5c44889e88b3] : List (Rule (edge ce8f428be4f3b7194))).get ([c410a81c8f2aab055, caf714ee957c4f354] : List (PortOrder.Rule (edge ce8f428be4f3b7194))).get 21 10 (by decide) (by decide) (by decide)

theorem cc17d5131d91dc4e6 : Universal (PendantPivot.Forward (edge cdf7c7778bbeb0e2f) {0, 1, 6} 0) 39 :=
  SingleCatalog.placed _ c4c42c95bd336b39e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]).get) ([]).get) false (by decide) (by decide) (by exact @cd3f8421151635833) (by decide)

theorem c98005bb4e790cc99 : Universal (edge ccec882bf01087fd2) 18 :=
  combine_pieces ccec882bf01087fd2 c4bcf9a234612eba6 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @cabf5cbd2a3104534) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c336e9ea171d2b351 : Universal (edge c287ff8e3213c7e59) 19 :=
  ScoreSeed.by_scores ([ce1ffef1b5fc5b740, c2d686c0e30581000, ce75f03a0f0c5070f] : List (Rule (edge c287ff8e3213c7e59))).get 19 7 10 (by decide) c6afd2788fd9e57d1

def c1529ea1cb086ebd7 : Rule (edge c00feae606ebc4972) :=
  labelled_rule c00feae606ebc4972 c4781a4657d72e7b6 cbf2c6c41539dacad ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @ccaa3cbef4caebe0e) (by decide) (by decide)

theorem cad60041707fb1479 : Universal (edge cdcd61a0054a5299b) 20 :=
  combine_pieces cdcd61a0054a5299b c228c78de7af7aa03 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @c98aca92ac0aad828) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cde25a147d91fd5dc : Universal (edge c72866877618bd2cf) 22 :=
  ScoreSeed.by_scores ([cec1c74fcdb82a0d9, c165c01092ba78db3, c360fc330b0775684] : List (Rule (edge c72866877618bd2cf))).get 22 10 12 (by decide) cc74cd2117936328d

theorem c039eb3890719b4da : Universal (edge c39f70b4a387715e8) 21 :=
  ScoreSeed.by_scores ([c7c80a7046e8f7851, c55a9454d65e45c2f, ccbb6f639c1182eb1] : List (Rule (edge c39f70b4a387715e8))).get 21 10 12 (by decide) (PortOrder.turn_middle (D:=edge c39f70b4a387715e8) (E:=edge c64f92866401bbb21) (by decide) cd94b42a530356369 (by decide))

def cf136e343e565c346 : Rule (edge c0b58e5c660970919) :=
  labelled_rule c0b58e5c660970919 c506505ea77394bb5 cd7f87eb00054d8fe ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cd7466d35a059cafa) (by decide) (by decide)

theorem c106548c5001a4844 : Universal (edge c64e348ddacc17336) 22 :=
  combine_pieces c64e348ddacc17336 c94eff8b939f52fac c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @ce2075ae6c30e8bc3) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c94731b67b22d33c4 : Universal (edge c39ee5c172d730ca5) 24 :=
  by_window ([c25eabf4451e9b933, c2cca387e80ef3c13] : List (Rule (edge c39ee5c172d730ca5))).get 24 12 0 (by decide) (by decide)

def c3024c956d2d8ff44 : Rule (edge c350f9f0b185be5a9) :=
  labelled_rule c350f9f0b185be5a9 c1b0d97c207cec39d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @cfd1518f88f540cc3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c876b0fb696c09726 : Universal (edge c51bb4b50f34efe4f) 17 :=
  combine_pieces c51bb4b50f34efe4f cc86aa639de38c3e5 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @c40f0bc00c58c4b98) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem ce89cac8549a3b981 : Universal (edge cd138f6fdfc335ba5) 18 :=
  combine_pieces cd138f6fdfc335ba5 c18463b402d3ecefa c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @cf0e8b777ba43b6ca) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c3a1a8e03524be743 : Universal (edge cf483a75a5d848bdf) 20 :=
  ScoreSeed.by_scores ([cf239eff33cf39348, c3866f934756fa3b7, cd8127ef0938a6b01] : List (Rule (edge cf483a75a5d848bdf))).get 20 8 11 (by decide) cafd294d99d5f7181

theorem c885780312f8af7ac : Universal (edge cdfb1e66d78be6697) 20 :=
  ScoreSeed.by_scores ([cf129c3fbd9226e06, c0ae0f4609a8609b1, c7ec9aa882c97be9c] : List (Rule (edge cdfb1e66d78be6697))).get 20 9 12 (by decide) c0d2937fe34d77df7

theorem ccc84d9689a7de498 : Universal (edge cd613adc6254e9e3a) 22 :=
  ScoreSeed.by_scores ([c76b7a3b395cea9c5, c6a7e21ac0c06d354, c48662ee9870b8a5d] : List (Rule (edge cd613adc6254e9e3a))).get 22 10 13 (by decide) c894d1b60714e5660

theorem c901efddf69a9f0fe : Universal (edge cef90499a8a306c55) 22 :=
  combine_pieces cef90499a8a306c55 c8352684c304e1816 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c6ff987ebf1ce9c92) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem cca69bc618513e22a : Universal (edge c04eb610216c07ba6) 23 :=
  ScoreSeed.by_scores ([c8cd2007bb7e4039a, c8e27eb5287026661, c82e1f2093dd0b313, c529e4b12f3cba06c] : List (Rule (edge c04eb610216c07ba6))).get 23 11 14 (by decide) (PortOrder.turn_middle (D:=edge c04eb610216c07ba6) (E:=edge cf8b0722c4a72aa53) (by decide) cb7a1f8e86412e82f (by decide))

def cd5521cb00eb58237 : Rule (edge c9ce51edbc04a662a) :=
  labelled_rule c9ce51edbc04a662a ced5d61173af1d22b c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4)]).get
    21 5 (by exact @c92251d9b783451c4) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cc4110e8bcee71de4 : Rule (edge ccf8bac45710f7ac1) :=
  labelled_rule ccf8bac45710f7ac1 cdf4a25be2f68f75f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c68b824301f32868a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfa0a043679a56396 : Universal (edge c57342a75260d32df) 17 :=
  combine_pieces c57342a75260d32df c736ce08a7084cacc c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @c48c0e9dc6be26cbe) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cea0b78fd1bafe531 : Rule (edge cbe2f84899dd416e9) :=
  labelled_rule cbe2f84899dd416e9 ced5d61173af1d22b c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    21 6 (by exact @c92251d9b783451c4) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c9757d75af34d578a : Universal (edge c21ad9d069112392c) 20 :=
  ScoreSeed.by_scores ([cc45b5839cc9c3275, c5272c5eef2670897, c319ec5c4b1b37526] : List (Rule (edge c21ad9d069112392c))).get 20 9 12 (by decide) c2ec39e12ba064d6f

theorem c46491dd1e21b69f4 : Universal (edge c407fb4ae0a333c69) 21 :=
  ScoreSeed.by_scores ([c32a1d4a1a973622b, c8d08ad4d2bb8e208, cd672b5adcf60aadc, cfc3d1b121461c5e3] : List (Rule (edge c407fb4ae0a333c69))).get 21 9 13 (by decide) cfb8584514c4b405b

def c6c84be0488b3d62a : Rule (edge ca6249a731e2d5ded) :=
  labelled_rule ca6249a731e2d5ded c506505ea77394bb5 c95b40a2f362adf65 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ca82d81585f31f22a) (by decide) (by decide)

def c7512bd0db8fbba97 : Rule (edge c26660f3368356356) :=
  labelled_rule c26660f3368356356 c0f7e36d3d6993625 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c61f695e03340633b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem s54pruned (j e : ℕ) (small : 12+j<22) (enough : s54coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c427fa205ae60c98c) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c99149b03615287e0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c12a9b762ba49d87a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c14616ac454dd049f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4dcf7b7eccdf57c0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c18330694a563c25a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cf4f44e008418d15b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc5426f82b5e0aa78 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cca812407e59bbabd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c289598879e416936 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c4f97e3275f802d55) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c928d73c3ef2393da (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c657bb1c660b3f066) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c614b8e2bc1baa4b9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cea01b4547445df76) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce57e7a6afc5e62fd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd257c038521390d0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca181f628b0b1b1a6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c13b6354467174333) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c48b9a0927fc0e8dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c446b7112474be9c2) (by omega)

theorem cc3af40c761cbdf68 : Universal (edge c507789983f03938b) 16 :=
  combine_pieces c507789983f03938b cbde8403872358809 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @c28e925d27848b65d) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c0c150a51c39a9bc2 : Rule (edge c2dbcb521e7f35929) :=
  labelled_rule c2dbcb521e7f35929 cadc444c732d5261f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c82e429b9cf1a5483) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c685083fc61dc11ea : Universal (edge cf44ed8d5cf0e28a6) 18 :=
  combine_pieces cf44ed8d5cf0e28a6 c6b93df5ababede08 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @c1e5a7323077fde33) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem s54r0t1 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c21ed2a7cd8e1181e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cefa0d603748e5ec1) (by decide)

theorem s54r1t1 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c90fb8f5aa228e814 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca0a6e75008cb4c70) (by decide)

theorem s54r2t1 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cbaa605461733b3ac (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cb3568e6899297494) (by decide)

theorem s54r3t1 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 3 1) 37 :=
  SingleCatalog.placed _ cc8fd248387a0562b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cc1c6a11ee347f101) (by decide)

theorem c6e468b8c0dc1f951 : Universal (edge c7f5bf6fa52743785) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7f5bf6fa52743785))).get ([cd21f82c2285d9630, cd0d1a9ed432286b1, c36fa52f3d9a912c9] : List (PortOrder.Rule (edge c7f5bf6fa52743785))).get 39 19 (by decide) (by decide) (by decide)

theorem s54r0t2 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c16bbedc202a3c9ab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cec4296c8438843b7) (by decide)

theorem s54r1t2 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c8df221a30ab03288 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ce2a2a640804e90dd) (by decide)

theorem s54r2t2 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 2 2) 37 :=
  SingleCatalog.placed _ ccc9b8d5a062b0bb7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cff4883ee816ced75) (by decide)

theorem s54r0t3 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c2dbd38bb6a5f0dc9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c92b994e38d11127b) (by decide)

theorem s55pruned (j e : ℕ) (small : 12+j<22) (enough : s55coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c70e251a014d3980c) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce41c7c6747691491 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c78b32790646c1623) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c800c1126daca5f85 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c7ddd3aade17121fc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1c32158764ea5f5e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5fa8b34c03f414ac) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c51717bb36ddf05e1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c0783d16bbf0709f5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1546dd49f6bc555c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c3977ed7b8e95817c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1b516ace5ff1a98a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c07b323e879bb406e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd80e3e90cb16438d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cbfebf7fe267066c8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c87b668504544bb15 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd99b52faa7c5f485) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2bfbaa81099bbba7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cfd4c70b9e07e8f0d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce7a70915d66158d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cf083e172dd030ca2) (by omega)

def c09a64f1048873464 : Rule (edge c0e8ea13dc16b9119) :=
  labelled_rule c0e8ea13dc16b9119 c826edf03fbecae4f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c1578d1a07278977e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c274945871e4aacb3 : Universal (edge c52df0cc243f9c8e9) 24 :=
  ScoreSeed.by_scores ([c8955f9a4c6ba457c, c949964bb659feea4] : List (Rule (edge c52df0cc243f9c8e9))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge c52df0cc243f9c8e9) (E:=edge cb0ea6e5c8bfa3fd5) (by decide) c94491c79e14a0109 (by decide))

def c4cf84e2253b533b5 : Rule (edge c34a2f0290f9c014c) :=
  labelled_rule c34a2f0290f9c014c cbc950584e4a82fb3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cc48ab5286c5d1474) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8b6ef964866170ee : Universal (edge cf62390cb1ae247fb) 26 :=
  ScoreSeed.by_scores ([c674bfabe7c15cb94, c2a3a29c25ddb2687, c9ca2eeb0cdfc85c0] : List (Rule (edge cf62390cb1ae247fb))).get 26 11 13 (by decide) (PortOrder.turn_middle (D:=edge cf62390cb1ae247fb) (E:=edge cf65e3720f88b4b54) (by decide) c31a74fc06c153865 (by decide))

def cd4a8d1dcf07fc97b : Rule (edge c0dd67cbdbc1c0728) :=
  labelled_rule c0dd67cbdbc1c0728 c5ac886648d4eef9c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c58baef865dce272e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd418eeb55521b869 : Universal (edge c162d567fab635a47) 18 :=
  combine_pieces c162d567fab635a47 cd87bd5ec55487cf9 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @c8dcc49e1d01c66fd) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem s55r0t1 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c545d3645d0017032 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c7b8eb50f9f5c511c) (by decide)

theorem s55r1t1 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cf63ee0c72fe5ac73 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c4c677f954ed972fb) (by decide)

theorem s55r2t1 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 2 1) 35 :=
  SingleCatalog.placed _ ca985c5da41f0b5e8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c31dd07f96a35ae6d) (by decide)

theorem s55r3t1 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 3 1) 37 :=
  SingleCatalog.placed _ cae56f959db318eae (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c8377bdf7ae182445) (by decide)

noncomputable def cb982c4b0544df7ae : PortOrder.Rule (edge c4cde94291d709e18) :=
  PortOrder.labelled c4cde94291d709e18 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c6e2ea9455862aba9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c6e2ea9455862aba9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c178a7f2f4ebfba40) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4cde94291d709e18.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c6e2ea9455862aba9 c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s55r0t2 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c13922181decc16e0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c920d40178d69a980) (by decide)

theorem s55r1t2 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 1 2) 35 :=
  SingleCatalog.placed _ cd2fef2c2250c2c89 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c3838c8ffad3a25f0) (by decide)

theorem s55r2t2 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 2 2) 37 :=
  SingleCatalog.placed _ cf27b496d20a727d7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c3b8a7cbc57e6466b) (by decide)

theorem s55r0t3 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 0 3) 35 :=
  SingleCatalog.placed _ ca040f0a212d1217f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c634de5de775fbad8) (by decide)

theorem s56pruned (j e : ℕ) (small : 12+j<22) (enough : s56coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c47ae0e481ce0ee65) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c32e0fee33a02f8ee (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce18176186419bac3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c97efc41742438203 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c00df733dcd45bc52) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6918018517ca15de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c62ee87414c4e5463) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfadbe47b31d30154 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c3af832cd10adf813) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdfe9179b12f3b573 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c01e288ff20690d06) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5392665fb056a6e7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c0bea83cc88ee0aa5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c594e6105b46e84b9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c4e8c88108f970bfc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c228482bf61eaf1ce (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ccbe4ae458fbfb70f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1fecd786fb451a2c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cff70003a1c18ac86) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc3226f25b07597b6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c389a860bef752f20) (by omega)

theorem c244a831b4e9e6f96 : Universal (edge cb9c76107cb1cc822) 20 :=
  by_window ([c1950a9c056437352, ca208bca04c895190] : List (Rule (edge cb9c76107cb1cc822))).get 20 0 10 (by decide) (by decide)

theorem ccec498d4f8c1deee : Universal (edge c9b6be4249e867711) 22 :=
  by_window ([c897bc161e69eac5b, c61bd619ad7e49518] : List (Rule (edge c9b6be4249e867711))).get 22 0 11 (by decide) (by decide)

def cada30b5192a774ea : Rule (edge cc049fe2f0eabb6d4) :=
  labelled_rule cc049fe2f0eabb6d4 c6908af8c87dfe9b6 cbde8403872358809 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @c28e925d27848b65d) (by decide) (by decide)

theorem c67c97953558f96aa : Universal (edge cd85bc3ad726a1f02) 21 :=
  combine_pieces cd85bc3ad726a1f02 c2a294b09280f5d0a cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 2 (by exact @c5e3fc3792b36a4f1) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c70ec8d043c88b75b : Rule (edge c52e347ee5ed89c79) :=
  labelled_rule c52e347ee5ed89c79 c6908af8c87dfe9b6 c6b93df5ababede08 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cad6b16d14ebaaee9) (by exact @c1e5a7323077fde33) (by decide) (by decide)

theorem s56r5t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 5 0) 40 :=
  SingleCatalog.placed _ ccd8bebc3d89058ac (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c2677064ad25638dc) (by decide)

theorem s56r0t1 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c92348b0efedf5c87 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cbe0c721720c4a1db) (by decide)

theorem s56r1t1 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c4b4abd29194c3174 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ccf4479625449823a) (by decide)

theorem s56r2t1 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cccfc17407724e8b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ccdb6510d0eba9d52) (by decide)

theorem s56r3t1 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c60fd1c32c4282dff (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ca5a0cfaff9ab851d) (by decide)

noncomputable def ca89f910fc37ba913 : PortOrder.Rule (edge c24ef1c80f8352013) :=
  PortOrder.labelled c24ef1c80f8352013 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7e9f5c5baa3afc8f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7e9f5c5baa3afc8f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cdcf455c7162b8984) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c24ef1c80f8352013.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7e9f5c5baa3afc8f c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s56r0t2 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c1af476070071bc17 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c479c6f277a333de8) (by decide)

theorem s56r1t2 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c535add9fe7e38059 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c82bd00f4c7941655) (by decide)

theorem s56r2t2 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c5a1d68262522fd0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c71be8d6724b5bc86) (by decide)

theorem s56r0t3 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c02b06194da1742e3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c4ac68846e68bdde1) (by decide)

def c15da6c17b3165db8 : Rule (edge c8492c28afe909291) :=
  labelled_rule c8492c28afe909291 c506505ea77394bb5 c070f0e96e50af418 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cc6595d8de18fa23c) (by decide) (by decide)

theorem s57pruned (j e : ℕ) (small : 12+j<22) (enough : s57coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c8492c28afe909291) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c83a733ab5ac60018 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cf6a4a809c1684f6f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf9a7d0ea5ec97747 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf78aa4de56f8bad5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c477bb32f9abfdfda (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c21bf51e64af88ecb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c51efa62bcd808aa5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c0340e35d56ebbfcb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0f431be9f360a8de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cf88481f596c12ea2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0b744f6ae99aff87 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cb81854383888b268) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd3c459e871ab3ae3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c7400e2380f64f65b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf59a4721eea35e42 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4328a4b98ad5b2eb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce95451f98a2b9942 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c0009cdb54f6e00db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0f1bcbdf7095bb3f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c982161c02604d490) (by omega)

def c464decb421970678 : Rule (edge c571468d4bae938cb) :=
  labelled_rule c571468d4bae938cb ce726becec4bbe5ec c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c49d32493c18a8fab) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf5e1cd769f34b877 : Universal (edge c4ada01250e64a010) 20 :=
  by_window ([c3db0e12e155d8028, c2f76c862e69433af] : List (Rule (edge c4ada01250e64a010))).get 20 0 10 (by decide) (by decide)

def c7ce84cd610d9bacf : Rule (edge ca4aba9745515d1ab) :=
  labelled_rule ca4aba9745515d1ab c83c7596e3c21cbcd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c0d90d09e9c6f516b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0177cb33eb905420 : Universal (edge c6bb94ef111c72daa) 14 :=
  combine_pieces c6bb94ef111c72daa c505d8983b6d8b4f7 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @cade92b2a637323b3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1bacbab1113256c4 : Rule (edge c4463991d3b876829) :=
  labelled_rule c4463991d3b876829 cf54d3cefe1de9488 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ce962ee8f7b037304) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cce0a5f7c6ce51a0d : Rule (edge c429b53aacb435f1f) :=
  labelled_rule c429b53aacb435f1f c506505ea77394bb5 cdc4aec6db22ace59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c970f36d4b028b501) (by decide) (by decide)

def c6db2858d09af4a98 : Rule (edge cdad0c56ae76bfe18) :=
  labelled_rule cdad0c56ae76bfe18 cd68a80f4b5c55700 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c08379ac5316b148b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb451293a529fb164 : Rule (edge c725557365fc08635) :=
  labelled_rule c725557365fc08635 c506505ea77394bb5 cdb3917c8a54070e4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cc6080debb857e957) (by decide) (by decide)

def c5afe2993bd74b76a : Rule (edge ccbd46e6f04f1f00e) :=
  labelled_rule ccbd46e6f04f1f00e c506505ea77394bb5 c99016e2eef8e11e4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c92e6b155b5dcf958) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

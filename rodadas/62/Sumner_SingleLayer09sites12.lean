import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x08
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x02
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x02
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c6bca624f19abc0c6 : Rule (edge c46c8b4b81ed3c374) :=
  labelled_rule c46c8b4b81ed3c374 cdf84bd73fa936e43 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 0 (by exact @c520db22a1faf38c6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce23213dec0a7ec10 : Universal (edge c46c8b4b81ed3c374) 16 :=
  by_window ([c023b6f2395eb7a8c, c6bca624f19abc0c6] : List (Rule (edge c46c8b4b81ed3c374))).get 16 8 0 (by decide) (by decide)

def cd23eba7be9b57904 : Rule (edge c6ab5f2e5bfc47e6b) :=
  labelled_rule c6ab5f2e5bfc47e6b c46c8b4b81ed3c374 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 0 (by exact @ce23213dec0a7ec10) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfcff6206f887b1cc : Universal (edge c6ab5f2e5bfc47e6b) 19 :=
  by_window ([cf707d02ce91a7307, cd23eba7be9b57904] : List (Rule (edge c6ab5f2e5bfc47e6b))).get 19 8 0 (by decide) (by decide)

theorem ce7570856550525f5 : Universal (edge c6feb1fcea8047560) 19 :=
  by_window ([c21806a9e3c3674c7, c20e4a2db83058fe4, ca5716b61146723f7] : List (Rule (edge c6feb1fcea8047560))).get 19 9 0 (by decide) (by decide)

def ccf4d1ff475f20562 : Rule (edge cf7edc1843306be7c) :=
  labelled_rule cf7edc1843306be7c c6feb1fcea8047560 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 0 (by exact @ce7570856550525f5) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c55b203986fe6efa1 : Universal (edge cf7edc1843306be7c) 26 :=
  by_window ([cf20260c63a89acce, ccf4d1ff475f20562] : List (Rule (edge cf7edc1843306be7c))).get 26 11 0 (by decide) (by decide)

theorem cd58102d7ce3b248b : Universal (edge c9c1b9820b09b61f6) 16 :=
  combine_pieces c9c1b9820b09b61f6 c46c8b4b81ed3c374 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @ce23213dec0a7ec10) (by exact @c23283b870e88006f) (by decide) (by decide)

def c9ba9cfdac4f857d1 : Rule (edge cf8c8cf4915297799) :=
  labelled_rule cf8c8cf4915297799 c506505ea77394bb5 c9c1b9820b09b61f6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd58102d7ce3b248b) (by decide) (by decide)

theorem cb504f5075511ac86 : Universal (edge c7ecf5887b2cac1c7) 18 :=
  by_window ([c1632297637b70d36, c6baadae4ac795b36, c55464d6b72db9f5a] : List (Rule (edge c7ecf5887b2cac1c7))).get 18 9 0 (by decide) (by decide)

def c8b502002fe6aa65f : Rule (edge c06f65a8e8b2ca9c4) :=
  labelled_rule c06f65a8e8b2ca9c4 c7ecf5887b2cac1c7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @cb504f5075511ac86) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c71f81a4994cefc23 : Universal (edge c06f65a8e8b2ca9c4) 20 :=
  by_window ([cbd56a985dded6959, cd78d71967dcf497a, c8b502002fe6aa65f] : List (Rule (edge c06f65a8e8b2ca9c4))).get 20 10 0 (by decide) (by decide)

def cbd07b2610b8db447 : Rule (edge cf8c8cf4915297799) :=
  labelled_rule cf8c8cf4915297799 c06f65a8e8b2ca9c4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13]).get
    20 0 (by exact @c71f81a4994cefc23) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cab4622942569d4ff : Universal (edge cf8c8cf4915297799) 23 :=
  ScoreSeed.by_scores ([c9ba9cfdac4f857d1, c9e74f26d87104155, c728232975f69635e, cbd07b2610b8db447] : List (Rule (edge cf8c8cf4915297799))).get 23 11 15 (by decide) cc3d0c489906153d0

def cb709b455b747ed64 : Rule (edge cb4d6adc9895b9434) :=
  labelled_rule cb4d6adc9895b9434 cf8c8cf4915297799 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 0 (by exact @cab4622942569d4ff) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c44481e35d4448175 : Universal (edge cb4d6adc9895b9434) 30 :=
  by_window ([c5426808eb7f57292, cb709b455b747ed64] : List (Rule (edge cb4d6adc9895b9434))).get 30 15 0 (by decide) (by decide)

theorem c015a8cda92d970e7 : Universal (edge c8280cd538930abaf) 16 :=
  combine_pieces c8280cd538930abaf c46c8b4b81ed3c374 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @ce23213dec0a7ec10) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cf4100ebe04307520 : Rule (edge cb8322177a4624ee2) :=
  labelled_rule cb8322177a4624ee2 c506505ea77394bb5 c8280cd538930abaf ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c015a8cda92d970e7) (by decide) (by decide)

theorem c2726d26c7a9da597 : Universal (edge c3f86b5770b3bf788) 16 :=
  combine_pieces c3f86b5770b3bf788 c5b851636421214b4 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @ca04ed987859690cd) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c9f5da68bf12c5a6d : Rule (edge c4ad7455594b7c4a7) :=
  labelled_rule c4ad7455594b7c4a7 c3f86b5770b3bf788 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 1 (by exact @c2726d26c7a9da597) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cf217d6d77290fecc : Universal (edge c67d9cdfeeb78e07d) 18 :=
  by_window ([ce97694c23209ded4, cf4d353281b5956b9, c77aff158352b0610] : List (Rule (edge c67d9cdfeeb78e07d))).get 18 9 0 (by decide) (by decide)

def c28034842d499f9ba : Rule (edge c7d3857fcdc4f97c9) :=
  labelled_rule c7d3857fcdc4f97c9 c67d9cdfeeb78e07d c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11]).get
    18 0 (by exact @cf217d6d77290fecc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c28e963020d34b059 : Universal (edge c7d3857fcdc4f97c9) 20 :=
  ScoreSeed.by_scores ([c5cf06a8efd447432, cbcf7e2d22d3dd65a, cd655a3265a9203f9, c28034842d499f9ba] : List (Rule (edge c7d3857fcdc4f97c9))).get 20 9 12 (by decide) cb23be51d252c0464

def c8ef94b1fa736d4b4 : Rule (edge c4ad7455594b7c4a7) :=
  labelled_rule c4ad7455594b7c4a7 c7d3857fcdc4f97c9 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inr ()), .inl 10, .inl 11, .inl 12]).get
    20 0 (by exact @c28e963020d34b059) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb183abd66c7b3636 : Universal (edge c4ad7455594b7c4a7) 22 :=
  ScoreSeed.by_scores ([c320a134d03cc1e84, c11d7d94c9f5a5126, c9f5da68bf12c5a6d, c8ef94b1fa736d4b4] : List (Rule (edge c4ad7455594b7c4a7))).get 22 10 12 (by decide) c30ccc9b4239868bc

def c31f2317eeb7e8096 : Rule (edge c4e384232a32b601b) :=
  labelled_rule c4e384232a32b601b c4ad7455594b7c4a7 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 0 (by exact @cb183abd66c7b3636) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1b4dff120a36bc99 : Universal (edge c4e384232a32b601b) 24 :=
  by_window ([cb76c220823bfb643, c10d1c36cf5d853f7, c31f2317eeb7e8096] : List (Rule (edge c4e384232a32b601b))).get 24 12 0 (by decide) (by decide)

def cb9026a87791e913d : Rule (edge cb8322177a4624ee2) :=
  labelled_rule cb8322177a4624ee2 c4e384232a32b601b c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @c1b4dff120a36bc99) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0269de7aa576a1fc : Universal (edge cb8322177a4624ee2) 26 :=
  ScoreSeed.by_scores ([cf4100ebe04307520, cc004d0529d2a4ded, cdeb3e97f7f749807, cb9026a87791e913d] : List (Rule (edge cb8322177a4624ee2))).get 26 12 15 (by decide) c20c6bf5d9429c928

def c6d33e89eea5038f8 : Rule (edge c3afe19e5c7b797f5) :=
  labelled_rule c3afe19e5c7b797f5 cb8322177a4624ee2 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @c0269de7aa576a1fc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc5d1d0d6c9e6151e : Universal (edge c3afe19e5c7b797f5) 32 :=
  by_window ([c40291d2c95519002, c6d33e89eea5038f8] : List (Rule (edge c3afe19e5c7b797f5))).get 32 15 0 (by decide) (by decide)

theorem c796d9de471c90286 : Universal (edge c7a98711c72072af1) 16 :=
  combine_pieces c7a98711c72072af1 c46c8b4b81ed3c374 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 5 (by exact @ce23213dec0a7ec10) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c3f70d726ed8a0757 : Rule (edge c679f5c10ee3c46a4) :=
  labelled_rule c679f5c10ee3c46a4 c506505ea77394bb5 c7a98711c72072af1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c796d9de471c90286) (by decide) (by decide)

def c0fcd0fd1ed1d070f : Rule (edge c679f5c10ee3c46a4) :=
  labelled_rule c679f5c10ee3c46a4 cb8322177a4624ee2 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @c0269de7aa576a1fc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c809afa1b3778348b : Universal (edge c679f5c10ee3c46a4) 28 :=
  ScoreSeed.by_scores ([c3f70d726ed8a0757, c1a30bf239f106e90, cd23ff2268ce78fa4, c0fcd0fd1ed1d070f] : List (Rule (edge c679f5c10ee3c46a4))).get 28 13 15 (by decide) c402814b0d253a4e4

def c4d37ea4a6ec89291 : Rule (edge c9ac3ecaaf303a109) :=
  labelled_rule c9ac3ecaaf303a109 c679f5c10ee3c46a4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    28 0 (by exact @c809afa1b3778348b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca9ce36ac390e32e9 : Universal (edge c9ac3ecaaf303a109) 34 :=
  by_window ([c63ec2c55fae4f57c, c4d37ea4a6ec89291] : List (Rule (edge c9ac3ecaaf303a109))).get 34 17 0 (by decide) (by decide)

theorem cbe4978f11d5eebd2 : Universal (edge c0f38adabefbeb494) 19 :=
  combine_pieces c0f38adabefbeb494 c6ab5f2e5bfc47e6b c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    19 6 (by exact @cfcff6206f887b1cc) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cfc4480b30e3fa9e6 : Rule (edge c4c724989e7cb8fe8) :=
  labelled_rule c4c724989e7cb8fe8 c506505ea77394bb5 c0f38adabefbeb494 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cbe4978f11d5eebd2) (by decide) (by decide)

theorem c9edbc47fc86d2bfb : Universal (edge c4c724989e7cb8fe8) 37 :=
  by_window ([cfc4480b30e3fa9e6, c5c31aa94f72582f3] : List (Rule (edge c4c724989e7cb8fe8))).get 37 0 6 (by decide) (by decide)

theorem s1pruned (j e : ℕ) (small : 12+j<19) (enough : s1coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c6ab5f2e5bfc47e6b) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c82c042589d150803 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c18091dda469635e9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf7edc1843306be7c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c55b203986fe6efa1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c349a66d0597c48d6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cb11f0231f599bd82) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb4d6adc9895b9434 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c44481e35d4448175) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3afe19e5c7b797f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cc5d1d0d6c9e6151e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9ac3ecaaf303a109 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @ca9ce36ac390e32e9) (by omega)
  · change 1≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4c724989e7cb8fe8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c9edbc47fc86d2bfb) (by omega)

theorem s1tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s1coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c0c10ec930310bd15))) (p:=8) (edge c6ab5f2e5bfc47e6b) {0} 3 ⟨s1labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge c6ab5f2e5bfc47e6b) {0} (by exact @cfcff6206f887b1cc)
    (by omega) (by decide) (fun h => by exact @s1pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c6b2e3399769d79c9 : Universal (edge c289115be5e124671) 22 :=
  by_window ([c661b1655e7025b6a, c772c505d608890b2, c6947c6e5120605b4] : List (Rule (edge c289115be5e124671))).get 22 0 11 (by decide) (by decide)

def cc507d6b61408aeb5 : Rule (edge cc4877d664b7dfc66) :=
  labelled_rule cc4877d664b7dfc66 c506505ea77394bb5 c289115be5e124671 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c6b2e3399769d79c9) (by decide) (by decide)

theorem cf62bf5ad70e94e3f : Universal (edge cc4877d664b7dfc66) 24 :=
  by_window ([ceb9e16783e3bf577, cb92b95c56f53bb6b, cc507d6b61408aeb5] : List (Rule (edge cc4877d664b7dfc66))).get 24 0 12 (by decide) (by decide)

def c7fbcbbb0b59afedf : Rule (edge c0c10ec930310bd15) :=
  labelled_rule c0c10ec930310bd15 c506505ea77394bb5 cc4877d664b7dfc66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cf62bf5ad70e94e3f) (by decide) (by decide)

theorem c839f8502a8bd27d4 : Universal (edge c0c10ec930310bd15) 29 :=
  by_window ([c37bc2f13f9a88987, c7fbcbbb0b59afedf] : List (Rule (edge c0c10ec930310bd15))).get 29 0 14 (by decide) (by decide)

theorem s1r0t0 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false 0 0) 29 :=
  SingleCatalog.placed _ c0c10ec930310bd15 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c839f8502a8bd27d4) (by decide)

theorem cf8c51e059d48c045 : Universal (edge c237c5c429f5d6b3f) 24 :=
  by_window ([cc8e1eff33117efa3, c08a1f888fc9f05b5, c13a1c2a3a65b1542] : List (Rule (edge c237c5c429f5d6b3f))).get 24 0 12 (by decide) (by decide)

def cec6876fdfd0c8585 : Rule (edge c0970c9a083b932bc) :=
  labelled_rule c0970c9a083b932bc c506505ea77394bb5 c237c5c429f5d6b3f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cf8c51e059d48c045) (by decide) (by decide)

theorem c1bf6e6acd38228af : Universal (edge c40499a3b98e96cea) 16 :=
  LeafCertificates.relabel c40499a3b98e96cea c46c8b4b81ed3c374 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @ce23213dec0a7ec10) (by decide)

def cc5fa350c4d6fca16 : Rule (edge c0970c9a083b932bc) :=
  labelled_rule c0970c9a083b932bc c40499a3b98e96cea c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3)]).get
    16 4 (by exact @c1bf6e6acd38228af) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c4bd67931f9ffe981 : Universal (edge c0970c9a083b932bc) 26 :=
  ScoreSeed.by_scores ([c7d17a301cc6bf0eb, c15e65e8e73a4da22, ca29e1a4ec768acfb, cec6876fdfd0c8585, cc5fa350c4d6fca16] : List (Rule (edge c0970c9a083b932bc))).get 26 10 13 (by decide) c68935ee192f149e1

def c90d27dce98f7f8c4 : Rule (edge c63a9731752924cca) :=
  labelled_rule c63a9731752924cca c506505ea77394bb5 c0970c9a083b932bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c4bd67931f9ffe981) (by decide) (by decide)

theorem c3239b9750cadb206 : Universal (edge c63a9731752924cca) 31 :=
  by_window ([c3c4d24612b041ab8, c90d27dce98f7f8c4, cec1151bed8a99785] : List (Rule (edge c63a9731752924cca))).get 31 0 15 (by decide) (by decide)

theorem s1r1t0 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false 1 0) 31 :=
  SingleCatalog.placed _ c63a9731752924cca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c3239b9750cadb206) (by decide)

theorem cd402765baf520032 : Universal (edge cc0bb463999ecb45a) 26 :=
  by_window ([cfee73d73a94d2b32, ce3bc32333138bcd8, c19535d5b2c58486c] : List (Rule (edge cc0bb463999ecb45a))).get 26 0 13 (by decide) (by decide)

def ce3434682431607dd : Rule (edge cadbfcb15cdaf4be4) :=
  labelled_rule cadbfcb15cdaf4be4 c506505ea77394bb5 cc0bb463999ecb45a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cd402765baf520032) (by decide) (by decide)

def c1421ebfe75168072 : Rule (edge cadbfcb15cdaf4be4) :=
  labelled_rule cadbfcb15cdaf4be4 c40499a3b98e96cea c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3), .inr (.inl 4)]).get
    16 5 (by exact @c1bf6e6acd38228af) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c54a36b55cabba73f : Universal (edge cadbfcb15cdaf4be4) 28 :=
  ScoreSeed.by_scores ([c1a8d2dd84bfd388f, c1a6a3861a138aedc, ca17749f2badb7875, ce3434682431607dd, c1421ebfe75168072] : List (Rule (edge cadbfcb15cdaf4be4))).get 28 12 14 (by decide) cf1bbe35d86dd1155

def c43f54f14c3fbf08a : Rule (edge cd6291b305deb0ff4) :=
  labelled_rule cd6291b305deb0ff4 c506505ea77394bb5 cadbfcb15cdaf4be4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c54a36b55cabba73f) (by decide) (by decide)

theorem caf280cde2c28cca2 : Universal (edge c0ca4077724920535) 19 :=
  LeafCertificates.relabel c0ca4077724920535 c6ab5f2e5bfc47e6b ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cfcff6206f887b1cc) (by decide)

def c0ac4587db4243bde : Rule (edge cd6291b305deb0ff4) :=
  labelled_rule cd6291b305deb0ff4 c0ca4077724920535 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4)]).get
    19 5 (by exact @caf280cde2c28cca2) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c34f33e0bc3ab69b0 : Universal (edge cd6291b305deb0ff4) 33 :=
  ScoreSeed.by_scores ([cb7cdcf5917720740, ca72bd30b5956fd96, c43f54f14c3fbf08a, c2888df03a6bc70d5, c0ac4587db4243bde] : List (Rule (edge cd6291b305deb0ff4))).get 33 14 16 (by decide) ccce290c6ba6aa87d

theorem s1r2t0 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false 2 0) 33 :=
  SingleCatalog.placed _ cd6291b305deb0ff4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c34f33e0bc3ab69b0) (by decide)

theorem c4b0ab76614d653b4 : Universal (edge cb75e4d8c0783277f) 22 :=
  by_window ([ce95808c4cb12462c, cafa1d770621ff668] : List (Rule (edge cb75e4d8c0783277f))).get 22 0 11 (by decide) (by decide)

def c450209db5bd2d874 : Rule (edge c203dcdafc44b9997) :=
  labelled_rule c203dcdafc44b9997 c506505ea77394bb5 cb75e4d8c0783277f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4b0ab76614d653b4) (by decide) (by decide)

theorem cef552250f3f12e30 : Universal (edge c714b1cd0c4915bdb) 14 :=
  LeafCertificates.relabel c714b1cd0c4915bdb cdf84bd73fa936e43 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @c520db22a1faf38c6) (by decide)

theorem c08e5e6408ea9fe3b : Universal (edge c85fe9aa94a0ab32f) 14 :=
  combine_pieces c85fe9aa94a0ab32f c714b1cd0c4915bdb c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0]).get
    14 1 (by exact @cef552250f3f12e30) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c308c6eda20a25c04 : Rule (edge c203dcdafc44b9997) :=
  labelled_rule c203dcdafc44b9997 c85fe9aa94a0ab32f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @c08e5e6408ea9fe3b) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cc228d8976aa5365a : Universal (edge c203dcdafc44b9997) 23 :=
  ScoreSeed.by_scores ([cbfd68f3c10e90917, c5ae7278adadf662d, c458ad43344c8a0f3, c450209db5bd2d874, c308c6eda20a25c04] : List (Rule (edge c203dcdafc44b9997))).get 23 9 11 (by decide) ce462b99b01e1d1f4

def cadcd917ff4607e09 : Rule (edge ce751b71358eb1230) :=
  labelled_rule ce751b71358eb1230 c506505ea77394bb5 c203dcdafc44b9997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cc228d8976aa5365a) (by decide) (by decide)

theorem c0894d185fab30746 : Universal (edge cdb0647c8c0822a94) 16 :=
  combine_pieces cdb0647c8c0822a94 c40499a3b98e96cea c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @c1bf6e6acd38228af) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cc975803c183c16ae : Rule (edge ce751b71358eb1230) :=
  labelled_rule ce751b71358eb1230 cdb0647c8c0822a94 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 3 (by exact @c0894d185fab30746) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf8f786046c93d845 : Universal (edge ce751b71358eb1230) 25 :=
  ScoreSeed.by_scores ([cd7c04a0d1f601049, c218267d14f45f5e7, c99e7ca06650715d3, cadcd917ff4607e09, cc975803c183c16ae] : List (Rule (edge ce751b71358eb1230))).get 25 9 12 (by decide) cc1ff208d8473b6a3

def ccd69e82f35e9387b : Rule (edge c10f6ce0147858200) :=
  labelled_rule c10f6ce0147858200 c506505ea77394bb5 ce751b71358eb1230 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cf8f786046c93d845) (by decide) (by decide)

theorem cb99408556f26b1a4 : Universal (edge c10f6ce0147858200) 31 :=
  by_window ([c9fef1678928f6461, ccd69e82f35e9387b, c6362b80154c65032] : List (Rule (edge c10f6ce0147858200))).get 31 0 14 (by decide) (by decide)

theorem s1r0t1 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false 0 1) 31 :=
  SingleCatalog.placed _ c10f6ce0147858200 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cb99408556f26b1a4) (by decide)

def c2cae12ebfb22feee : Rule (edge ccf360c4611c0d2b6) :=
  labelled_rule ccf360c4611c0d2b6 c85fe9aa94a0ab32f c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3)]).get
    14 4 (by exact @c08e5e6408ea9fe3b) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c886c4a51610578a2 : Rule (edge c19fc96e0029a3c04) :=
  labelled_rule c19fc96e0029a3c04 cf3826f9c199368d0 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 3)]).get
    13 4 (by exact @ce21104a8259b9205) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cf7561b4f785d410b : Rule (edge c19fc96e0029a3c04) :=
  labelled_rule c19fc96e0029a3c04 c506505ea77394bb5 ca31b558eacfa46cb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c5ad2dcf3bd517889) (by decide) (by decide)

theorem c3db39c69e7245f07 : Universal (edge c19fc96e0029a3c04) 23 :=
  ScoreSeed.by_scores ([cc8cc68b86f7fd88c, c470218a27c67068d, cb13a5d335d6564c2, c886c4a51610578a2, cf7561b4f785d410b] : List (Rule (edge c19fc96e0029a3c04))).get 23 10 12 (by decide) c02019c9e4f12ee1f

def ceea0b32dac5acb86 : Rule (edge ccf360c4611c0d2b6) :=
  labelled_rule ccf360c4611c0d2b6 c506505ea77394bb5 c19fc96e0029a3c04 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c3db39c69e7245f07) (by decide) (by decide)

theorem c16110eb50e25d74a : Universal (edge ccf360c4611c0d2b6) 24 :=
  ScoreSeed.by_scores ([c5c80531d978b32e1, cf846df5aee5e60f8, c41aea57e926d1ce8, c2cae12ebfb22feee, ceea0b32dac5acb86] : List (Rule (edge ccf360c4611c0d2b6))).get 24 10 12 (by decide) c7fce186dd170259c

def c6bd8c12aa393e2de : Rule (edge c8cc37b33615591f9) :=
  labelled_rule c8cc37b33615591f9 c506505ea77394bb5 ccf360c4611c0d2b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c16110eb50e25d74a) (by decide) (by decide)

def c81e26a43e0bdf18e : Rule (edge c8cc37b33615591f9) :=
  labelled_rule c8cc37b33615591f9 cdb0647c8c0822a94 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3)]).get
    16 4 (by exact @c0894d185fab30746) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem ce3016aba6db1f287 : Universal (edge c8cc37b33615591f9) 27 :=
  ScoreSeed.by_scores ([ca12195ea509c8178, c747a7f8662e4c7d6, c35645f6194ed8418, c6bd8c12aa393e2de, c81e26a43e0bdf18e] : List (Rule (edge c8cc37b33615591f9))).get 27 11 14 (by decide) cf3a3e3588a82706e

def c1a82ae9a97bd2e67 : Rule (edge c52965a2face6450a) :=
  labelled_rule c52965a2face6450a c506505ea77394bb5 c8cc37b33615591f9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @ce3016aba6db1f287) (by decide) (by decide)

theorem cb58ee6ba3c1525de : Universal (edge c52965a2face6450a) 33 :=
  by_window ([c39b5ad83ac98fff5, c1a82ae9a97bd2e67, c30ad7bb7d75945f5] : List (Rule (edge c52965a2face6450a))).get 33 0 16 (by decide) (by decide)

theorem s1r1t1 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false 1 1) 33 :=
  SingleCatalog.placed _ c52965a2face6450a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cb58ee6ba3c1525de) (by decide)

theorem s1proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false r t)
    (29+2*r+2*t+s1cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c0c10ec930310bd15) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s1cost r t)
  unfold s1cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s1r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s1r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s1r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s1r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s1r1t1 R ht
  exact s1tail r t _ (by omega) (by omega) R ht

noncomputable def s1 : SingleCatalog.Site :=
  ⟨"c16-028354051",c0c10ec930310bd15,8,false,s1cost,1,s1cap,fun r t => by exact @s1proved r t⟩

def c31246348cc1eb474 : Rule (edge c9b6e1bec90c9c87f) :=
  labelled_rule c9b6e1bec90c9c87f c506505ea77394bb5 cae17a67a6dc1edd0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c1718831b5111bb02) (by decide) (by decide)

theorem c8e5a2595c06082c3 : Universal (edge c9b6e1bec90c9c87f) 28 :=
  by_window ([cb7f61f54470f5c8d, c31246348cc1eb474] : List (Rule (edge c9b6e1bec90c9c87f))).get 28 0 12 (by decide) (by decide)

def c40668dfa18cdd88a : Rule (edge ccf5e0d26e91e1cc5) :=
  labelled_rule ccf5e0d26e91e1cc5 c506505ea77394bb5 cdc668c0c3d596241 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cb3ac6f14275f3ee2) (by decide) (by decide)

theorem ce6d931fa4a056bcc : Universal (edge ccf5e0d26e91e1cc5) 30 :=
  by_window ([c40668dfa18cdd88a, c148ec7403f9c1494] : List (Rule (edge ccf5e0d26e91e1cc5))).get 30 0 13 (by decide) (by decide)

theorem s2pruned (j e : ℕ) (small : 12+j<16) (enough : s2coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cd2168987b331593a) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc2200d9ae196df88 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7cc2d9b8322f93e2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caa0d6ba91a31817d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4d544cf731137321) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9b6e1bec90c9c87f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c8e5a2595c06082c3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccf5e0d26e91e1cc5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ce6d931fa4a056bcc) (by omega)

theorem s2tail (r t e : ℕ) (degree : 1≤r+2*t+e) (core : s2coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c0c10ec930310bd15)) (p:=12) (edge cd2168987b331593a) {0} 3 ⟨s2labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=16) (a:=3+r) (extra:=e) (edge cd2168987b331593a) {0} (by exact @ca4ef6e1c3bfe1dfd)
    (by omega) (by decide) (fun h => by exact @s2pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s2r0t0 : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c0c10ec930310bd15 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c839f8502a8bd27d4) (by decide)

theorem s2proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c0c10ec930310bd15) 12 true r t)
    (29+2*r+2*t+s2cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c0c10ec930310bd15) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s2cost r t)
  unfold s2cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s2r0t0 R ht
  exact s2tail r t _ (by omega) (by omega) R ht

noncomputable def s2 : SingleCatalog.Site :=
  ⟨"c16-028354051",c0c10ec930310bd15,12,true,s2cost,0,s2cap,fun r t => by exact @s2proved r t⟩

def c918fe14ec851dbd9 : Rule (edge c89e0580b0babf6bc) :=
  labelled_rule c89e0580b0babf6bc c506505ea77394bb5 cef709fd2d8ef232f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c7d4632bf9b964768) (by decide) (by decide)

theorem c7989c30d022bdc14 : Universal (edge c89e0580b0babf6bc) 24 :=
  by_window ([c918fe14ec851dbd9, c4f149ee4918bf7a0] : List (Rule (edge c89e0580b0babf6bc))).get 24 0 11 (by decide) (by decide)

def cbb0478ca7275d621 : Rule (edge cf23945dc5d8d76c5) :=
  labelled_rule cf23945dc5d8d76c5 c506505ea77394bb5 c5e475ffd95c6689f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c80ac30b7f2489da4) (by decide) (by decide)

theorem ca3f1d10c3f4e112a : Universal (edge cf23945dc5d8d76c5) 28 :=
  ScoreSeed.by_scores ([cf87d7ac8b04a8449, cbb0478ca7275d621] : List (Rule (edge cf23945dc5d8d76c5))).get 28 12 15 (by decide) cdb4f5b7daf50adfb

def c5ee210161e58a0c2 : Rule (edge c6b820b368977436c) :=
  labelled_rule c6b820b368977436c c506505ea77394bb5 c89bafd252be41ef3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c0c28873abbed1615) (by decide) (by decide)

theorem cd71e7b23184e9241 : Universal (edge c6b820b368977436c) 30 :=
  ScoreSeed.by_scores ([c2ec518c1e9a89758, c5ee210161e58a0c2] : List (Rule (edge c6b820b368977436c))).get 30 13 17 (by decide) ca9a86f182ef7d4cf

def c0cc92a930091297e : Rule (edge c3d0664fe1e8e18ab) :=
  labelled_rule c3d0664fe1e8e18ab c506505ea77394bb5 c06f181a50e60e370 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c38041a2b0add02ad) (by decide) (by decide)

theorem c03cf1dde8009a518 : Universal (edge c3d0664fe1e8e18ab) 32 :=
  ScoreSeed.by_scores ([c3c87980550562b13, c0cc92a930091297e] : List (Rule (edge c3d0664fe1e8e18ab))).get 32 14 19 (by decide) c1bbc71b235e7adc7

theorem s40pruned (j e : ℕ) (small : 12+j<20) (enough : s40coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cbb74eeeff018e29d) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c89e0580b0babf6bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7989c30d022bdc14) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c53666c4ff700f820 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c730ac0cdfd0b79a8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf23945dc5d8d76c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca3f1d10c3f4e112a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6b820b368977436c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cd71e7b23184e9241) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3d0664fe1e8e18ab (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c03cf1dde8009a518) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7291df57051d23dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cf7a6fc4c9ad5dbaa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c296f40ff0688c874 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cb945a4dfda6f5e28) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6875aafc32ba3b30 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9ec3d30e5b3e783d) (by omega)

theorem s40tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s40coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6ec3a52f9a33f53b)) (p:=3) (edge cbb74eeeff018e29d) {2} 3 ⟨s40labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cbb74eeeff018e29d) {2} (by exact @cf199add7cdac1972)
    (by omega) (by decide) (fun h => by exact @s40pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c0b5a42cb266d334c : Rule (edge c6ec3a52f9a33f53b) :=
  labelled_rule c6ec3a52f9a33f53b c506505ea77394bb5 c70e94b57c3c590b1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ceb32a95ded641b6a) (by decide) (by decide)

theorem c230db5b3278b9828 : Universal (edge c6ec3a52f9a33f53b) 29 :=
  ScoreSeed.by_scores ([c9c6ec1b8549ac300, c0b5a42cb266d334c] : List (Rule (edge c6ec3a52f9a33f53b))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge c6ec3a52f9a33f53b) (E:=edge cdba67eec6284c51c) (by decide) cfd2aa76a84aac651 (by decide))

theorem s40r0t0 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 0 0) 29 :=
  SingleCatalog.placed _ c6ec3a52f9a33f53b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c230db5b3278b9828) (by decide)

def c6d128095df495b88 : Rule (edge cacd80a922d6f13f3) :=
  labelled_rule cacd80a922d6f13f3 c506505ea77394bb5 c2c69c37ca23be05f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cc3a88cf09b8c61d9) (by decide) (by decide)

theorem c3eacea7efa0155d4 : Universal (edge cacd80a922d6f13f3) 31 :=
  ScoreSeed.by_scores ([c5683646689414ded, c6d128095df495b88] : List (Rule (edge cacd80a922d6f13f3))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge cacd80a922d6f13f3) (E:=edge cc52e165e1607c7bf) (by decide) cfdde02954f10304a (by decide))

theorem s40r1t0 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 1 0) 31 :=
  SingleCatalog.placed _ cacd80a922d6f13f3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c3eacea7efa0155d4) (by decide)

def cabc8691c04b3e0da : Rule (edge c14d47e3d34357db8) :=
  labelled_rule c14d47e3d34357db8 c506505ea77394bb5 cafedc84ab54e1c18 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c08443347be7f1fa6) (by decide) (by decide)

theorem c70b4736c899e9e95 : Universal (edge c14d47e3d34357db8) 33 :=
  ScoreSeed.by_scores ([ceffae35bea9cc467, cabc8691c04b3e0da, c22e0706a7dadbfb0] : List (Rule (edge c14d47e3d34357db8))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c14d47e3d34357db8) (E:=edge ccfda462111fbc5c2) (by decide) cf6f7af3af6a01d32 (by decide))

theorem s40r2t0 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 2 0) 33 :=
  SingleCatalog.placed _ c14d47e3d34357db8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c70b4736c899e9e95) (by decide)

def c300dc17fd8f5f5d9 : Rule (edge ce58ac5c82aabc6fc) :=
  labelled_rule ce58ac5c82aabc6fc c506505ea77394bb5 c24335fde352c2900 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4c9984e5a7ea3bdd) (by decide) (by decide)

theorem ce5b7e8973f493cd3 : Universal (edge ce58ac5c82aabc6fc) 35 :=
  ScoreSeed.by_scores ([ccc9837bac54a57c4, c300dc17fd8f5f5d9, c9c8c40e730445719] : List (Rule (edge ce58ac5c82aabc6fc))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge ce58ac5c82aabc6fc) (E:=edge cd06f0c44d88ed1b9) (by decide) c39e1cd6ce27563e9 (by decide))

theorem s40r3t0 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 3 0) 35 :=
  SingleCatalog.placed _ ce58ac5c82aabc6fc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce5b7e8973f493cd3) (by decide)

def c5e4cc990f333c71e : Rule (edge c40918dbb466a0a0d) :=
  labelled_rule c40918dbb466a0a0d c506505ea77394bb5 cf11ed0f8f30f4182 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c5183eefeb54fb5b6) (by decide) (by decide)

theorem c58ff597f1c0b3bc3 : Universal (edge c40918dbb466a0a0d) 37 :=
  ScoreSeed.by_scores ([c211596d7c7feb029, c5e4cc990f333c71e, c273147356ace3064] : List (Rule (edge c40918dbb466a0a0d))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge c40918dbb466a0a0d) (E:=edge cfc2ab26bd0918d96) (by decide) c17df15b186e32678 (by decide))

theorem s40r4t0 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 4 0) 37 :=
  SingleCatalog.placed _ c40918dbb466a0a0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c58ff597f1c0b3bc3) (by decide)

def cf82a279cc6914c2e : Rule (edge c30ee9caa9d5b69c0) :=
  labelled_rule c30ee9caa9d5b69c0 c506505ea77394bb5 ce82e7037d58b24ed ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c23bf0a9958155b62) (by decide) (by decide)

theorem c11cf4f3916ff9580 : Universal (edge c30ee9caa9d5b69c0) 31 :=
  ScoreSeed.by_scores ([c5be10f4119298d22, cf82a279cc6914c2e] : List (Rule (edge c30ee9caa9d5b69c0))).get 31 13 18 (by decide) caa4df3be9dfa28fb

theorem s40r0t1 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c30ee9caa9d5b69c0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c11cf4f3916ff9580) (by decide)

def c7d07e760c926affb : Rule (edge caac4a31179d277f5) :=
  labelled_rule caac4a31179d277f5 c506505ea77394bb5 cd30023222afc9ded ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ca7bee42ff697644b) (by decide) (by decide)

def c58d277b1c18ee70f : Rule (edge caac4a31179d277f5) :=
  labelled_rule caac4a31179d277f5 c4038fb9b25c265fd c84c2a039c5128d73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c6bafa11a0276bc19) (by decide) (by decide)

theorem c61fa96e38a0f112d : Universal (edge caac4a31179d277f5) 33 :=
  ScoreSeed.by_scores ([c2110590a34750c52, c7d07e760c926affb, c58d277b1c18ee70f] : List (Rule (edge caac4a31179d277f5))).get 33 14 19 (by decide) c85d73512e87f2b18

theorem s40r1t1 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 1 1) 33 :=
  SingleCatalog.placed _ caac4a31179d277f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c61fa96e38a0f112d) (by decide)

def c172ffa8ea597c679 : Rule (edge c9a838b79ae616358) :=
  labelled_rule c9a838b79ae616358 c506505ea77394bb5 cf1df297981e5e8ef ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf58caa91fac1c795) (by decide) (by decide)

def cfe022f4fbe575395 : Rule (edge c9a838b79ae616358) :=
  labelled_rule c9a838b79ae616358 c23c160a343dda29e c84c2a039c5128d73 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c6bafa11a0276bc19) (by decide) (by decide)

theorem ca21ec3cc210ae72d : Universal (edge c9a838b79ae616358) 35 :=
  ScoreSeed.by_scores ([c827a139debc88cdc, c172ffa8ea597c679, cfe022f4fbe575395] : List (Rule (edge c9a838b79ae616358))).get 35 15 19 (by decide) c2888c6ebee687979

theorem s40r2t1 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 2 1) 35 :=
  SingleCatalog.placed _ c9a838b79ae616358 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca21ec3cc210ae72d) (by decide)

def c04b94f48f6be0955 : Rule (edge c295c8aa767693dbe) :=
  labelled_rule c295c8aa767693dbe c506505ea77394bb5 cafe0533d0ee97d5d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c900f27dcff6947e3) (by decide) (by decide)

def cec64c8613764c2ea : Rule (edge c295c8aa767693dbe) :=
  labelled_rule c295c8aa767693dbe c333a878e83ea8d96 c01cb2b4890a03214 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c5f572e14daa4b25b) (by decide) (by decide)

theorem c2539a352736125df : Universal (edge c295c8aa767693dbe) 33 :=
  ScoreSeed.by_scores ([c196336c51a6a6aa8, c04b94f48f6be0955, cec64c8613764c2ea] : List (Rule (edge c295c8aa767693dbe))).get 33 14 19 (by decide) c2f4acee05747399f

theorem s40r0t2 : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true 0 2) 33 :=
  SingleCatalog.placed _ c295c8aa767693dbe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c2539a352736125df) (by decide)

theorem s40proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true r t)
    (29+2*r+2*t+s40cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6ec3a52f9a33f53b) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s40cost r t)
  unfold s40cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s40r0t2 R ht
  exact s40tail r t _ (by omega) (by omega) R ht

noncomputable def s40 : SingleCatalog.Site :=
  ⟨"c16-118500077",c6ec3a52f9a33f53b,3,true,s40cost,0,s40cap,fun r t => by exact @s40proved r t⟩

theorem s45pruned (j e : ℕ) (small : 12+j<21) (enough : s45coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ca49ed4195f423b48) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdabdd0480ba06589 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c1bdb745c747ad31a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4efb03b1b51c2bfa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9243573465ec0024) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c276f5aecc933e5b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cab361c3022b57902) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cba7570fd63d97d81 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb04f85faf0dedf93) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdb49f1b8db16c5fa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c1da0baeda9585247) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd9b06b0ae0c77e9f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c592c6aa3379ff085) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce489a9509e2157b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c112872f47560000a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c39027cf16df119e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cebee21abc4ead3ff) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c09b78061c4cef287 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5a5aa88d61b7cd7a) (by omega)

theorem s45tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s45coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c7020a41d88e61879)) (p:=12) (edge ca49ed4195f423b48) {11} 3 ⟨s45labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge ca49ed4195f423b48) {11} (by exact @c986b1c23077574b2)
    (by omega) (by decide) (fun h => by exact @s45pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s45r0t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c7020a41d88e61879 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c2c8be08101f51976) (by decide)

theorem s45r1t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cc1281ab4dce7335b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8e980532318ca31b) (by decide)

theorem s45r2t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c178e71ce8e22c7c4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c815eaab88b24cbb9) (by decide)

theorem s45r3t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c73b27422acd842cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc111f8ceca253e77) (by decide)

def c7eb6cf6cef06ae6a : Rule (edge ce7ec99ac8c66809b) :=
  labelled_rule ce7ec99ac8c66809b c506505ea77394bb5 c549e7c43d2e2a1d8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c7c3f38362ba0ceed) (by decide) (by decide)

theorem cea803e626bc3c150 : Universal (edge ce7ec99ac8c66809b) 37 :=
  ScoreSeed.by_scores ([c76dc92585416add8, c7eb6cf6cef06ae6a, cc446ead6b7dbfcca] : List (Rule (edge ce7ec99ac8c66809b))).get 37 16 18 (by decide) c03c069c628bb633d

theorem s45r4t0 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 4 0) 37 :=
  SingleCatalog.placed _ ce7ec99ac8c66809b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cea803e626bc3c150) (by decide)

theorem s45r0t1 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c29edca31e17ffc2e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c383290b3cd3b0b21) (by decide)

theorem s45r1t1 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c7f68ed8236f56581 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c2a45a18bbc3517fb) (by decide)

theorem s45r2t1 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cddd47468db4c3b6b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce281c76d4f1e14ed) (by decide)

def c0a186413e4f378eb : Rule (edge ca71549c8bfb1427e) :=
  labelled_rule ca71549c8bfb1427e c506505ea77394bb5 cc9dcd6b2a1a4d5e8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1c3bbb6d3b196b24) (by decide) (by decide)

theorem c43bd955a7d7c166d : Universal (edge ca71549c8bfb1427e) 37 :=
  ScoreSeed.by_scores ([c43031f3e3bdd591a, c0a186413e4f378eb, c3acd67280a05d58b] : List (Rule (edge ca71549c8bfb1427e))).get 37 16 18 (by decide) ca1cb0ca901243209

theorem s45r3t1 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 3 1) 37 :=
  SingleCatalog.placed _ ca71549c8bfb1427e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c43bd955a7d7c166d) (by decide)

theorem c817501ae3095a691 : Universal (edge c2749f9959765d67c) 33 :=
  ScoreSeed.by_scores ([c9db49d684037b11a, cc0d46574ba4384b4] : List (Rule (edge c2749f9959765d67c))).get 33 14 18 (by decide) ccb82efb37f5a8972

theorem s45r0t2 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c2749f9959765d67c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c817501ae3095a691) (by decide)

theorem c18f707dc0545b8dc : Universal (edge ca348063fec876f2f) 35 :=
  ScoreSeed.by_scores ([c66b0d00d57cf68d8, c9bb6c464c37b925e, c33aa3574c96ed4f6] : List (Rule (edge ca348063fec876f2f))).get 35 15 18 (by decide) c45479f5725c542e0

theorem s45r1t2 : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true 1 2) 35 :=
  SingleCatalog.placed _ ca348063fec876f2f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c18f707dc0545b8dc) (by decide)

theorem s45proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c7020a41d88e61879) 12 true r t)
    (29+2*r+2*t+s45cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c7020a41d88e61879) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s45cost r t)
  unfold s45cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s45r1t2 R ht
  exact s45tail r t _ (by omega) (by omega) R ht

noncomputable def s45 : SingleCatalog.Site :=
  ⟨"c16-125423854",c7020a41d88e61879,12,true,s45cost,0,s45cap,fun r t => by exact @s45proved r t⟩

theorem s87tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s87coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ce8be5f7fffb06ba2)) (p:=9) (edge cce8cfb9e2c3ceaea) {0} 3 ⟨s87labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge cce8cfb9e2c3ceaea) {0} (by exact @c7d02b80a61df7542)
    (by omega) (by decide) (fun h => by exact @s87pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s87r5t0 : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true 5 0) 39 :=
  SingleCatalog.placed _ c5cb93853a4ca0c11 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c003ae383f01e6b5c) (by decide)

theorem s87proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true r t)
    (29+2*r+2*t+s87cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce8be5f7fffb06ba2) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s87cost r t)
  unfold s87cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s87r1t2 R ht
  exact s87tail r t _ (by omega) (by omega) R ht

noncomputable def s87 : SingleCatalog.Site :=
  ⟨"c16-226807522",ce8be5f7fffb06ba2,9,true,s87cost,0,s87cap,fun r t => by exact @s87proved r t⟩

theorem s88pruned (j e : ℕ) (small : 12+j<20) (enough : s88coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4d4e49288a009e13) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c55a8ac3e0118c94b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c2c0e25ce80b52fe1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc21350d98631b6bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c0cd20fa91f0babe7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c82d78c6da91e6013 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc2d357cb035abcf1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5f98489dcb459391 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c45552f500559b7c7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c255f4643803f005e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c82b8f3366a415b4e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ed0f59bfbdcde6b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cd3c732d24d14bc29) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3fe105d0d3fd89c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6a2e8b1abfe8c8c6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb7f53e82d9696629 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4f86e0bb64a86689) (by omega)

theorem s88tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s88coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9b9657bd11d4544a)) (p:=5) (edge c4d4e49288a009e13) {0} 3 ⟨s88labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c4d4e49288a009e13) {0} (by exact @cd656f10873c564e8)
    (by omega) (by decide) (fun h => by exact @s88pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s88proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true r t)
    (29+2*r+2*t+s88cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9b9657bd11d4544a) 5 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s88cost r t)
  unfold s88cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s88r0t2 R ht
  exact s88tail r t _ (by omega) (by omega) R ht

noncomputable def s88 : SingleCatalog.Site :=
  ⟨"c16-226807538",c9b9657bd11d4544a,5,true,s88cost,0,s88cap,fun r t => by exact @s88proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

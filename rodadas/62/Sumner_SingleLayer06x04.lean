import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x10
import Sumner_SingleLayer04x08
import Sumner_SingleLayer04x09
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer05x05

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s109r0t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c002d60b1115d3a06 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c84ad4a83a4370cd5) (by decide)

theorem s109r1t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c56b1f2edccfb1d04 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cb8b4322b1cce1a8f) (by decide)

theorem s109r2t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c08785ec0955e7eee (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c6152e6d1e81dba80) (by decide)

theorem s109r3t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cc240c2b2b6c03fc8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc182c003351dca54) (by decide)

theorem s109r4t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c4f8d4a615130f054 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc1e6370ce9ab2a48) (by decide)

theorem ce1ff4d288bf3e705 : Universal (edge cc528ee59d9f0f81c) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc528ee59d9f0f81c))).get ([c61a530169a092035, ca69d75238d210e72] : List (PortOrder.Rule (edge cc528ee59d9f0f81c))).get 39 19 (by decide) (by decide) (by decide)

noncomputable def cf2543153c90b7da3 : PortOrder.Rule (edge c8436d031756ca05c) :=
  PortOrder.labelled c8436d031756ca05c (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2b0eff43ec40f6e4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c2b0eff43ec40f6e4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c597b9c4ad7996b62) (by exact @c7227043c9b76d235))
    c493e2c340f116be8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8436d031756ca05c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c2b0eff43ec40f6e4 c506505ea77394bb5) p)) (c493e2c340f116be8 e.1) (c493e2c340f116be8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s109r0t1 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cd55ccfc31c7666bf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c32f68dcb6ac29795) (by decide)

theorem s109r1t1 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c395b8369bd472670 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5a7e085b192289b5) (by decide)

theorem s109r2t1 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cc1709b1cd63556fc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c0361358de4662e7d) (by decide)

theorem s109r3t1 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c6db6545016401826 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c00afbf236bf593bd) (by decide)

theorem c6db8f057d0e6f1bb : Universal (edge c64c9ce40724b0a50) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c64c9ce40724b0a50))).get ([cde563fff9fb16c34, ccad4486718988c55] : List (PortOrder.Rule (edge c64c9ce40724b0a50))).get 39 19 (by decide) (by decide) (by decide)

theorem s109r0t2 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c16f162719eb3ad1d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c95af9d833383810f) (by decide)

theorem s109r1t2 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c4e0e66791c221734 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cf202fd838cb87114) (by decide)

theorem s109r2t2 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 2 2) 37 :=
  SingleCatalog.placed _ cc8ad2cc7a254e9ef (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c5ba210e6923b31b8) (by decide)

theorem s109r0t3 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 0 3) 35 :=
  SingleCatalog.placed _ cc3d85b48f876ee39 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c672f6cd63f742ecd) (by decide)

def cf23f89ace05dcefa : Rule (edge c0021955d27fb4c84) :=
  labelled_rule c0021955d27fb4c84 c506505ea77394bb5 c49484f6c3f007880 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cf439b9380e7299ed) (by decide) (by decide)

theorem s110pruned (j e : ℕ) (small : 12+j<20) (enough : s110coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0021955d27fb4c84) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc60b2f5b8d8b9aa1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cadeaa5d77fd1bada) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cef1c0d1c0ec343e5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c5298651d2a01d606) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20205acaf6c990e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4f36430b669c1ba9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c002d60b1115d3a06 (Sum.elim (Option.elim · 8 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]).get) ([9, 10, 11]).get) false (by decide) (by decide) (by exact @c84ad4a83a4370cd5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2702e54a22874d7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb5471ecfae46ca7c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c302fbea7c1c413bd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2e3d3b74d08aa591) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6591025ce125da1c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c704933b4ab8e0aa6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cec1b20fddc03b9c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @caa7c7488f9b65ddf) (by omega)

def c9d469830c8fac744 : Rule (edge cbe8e4d010d6a1335) :=
  labelled_rule cbe8e4d010d6a1335 cdf16c207309b8371 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c0249ce7cc894dd79) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0c5039fb2ba8b172 : Rule (edge c18d4cf7f086e720d) :=
  labelled_rule c18d4cf7f086e720d c333a878e83ea8d96 c6b93df5ababede08 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c1e5a7323077fde33) (by decide) (by decide)

theorem s110r0t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 0 1) 31 :=
  SingleCatalog.placed _ cabe88978e7b0acd4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5c6f67bbd9bc8115) (by decide)

theorem s110r1t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 1 1) 33 :=
  SingleCatalog.placed _ cf42a83503839e6db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cfc7ec484345ebfeb) (by decide)

theorem s110r2t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c559dd1da36ac13c9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca7d016159d4d6ed3) (by decide)

theorem s110r0t2 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 0 2) 33 :=
  SingleCatalog.placed _ c4142b01ac150c625 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4713a21ede1d2186) (by decide)

theorem s111pruned (j e : ℕ) (small : 12+j<20) (enough : s111coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0021955d27fb4c84) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc60b2f5b8d8b9aa1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cadeaa5d77fd1bada) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cef1c0d1c0ec343e5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c5298651d2a01d606) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20205acaf6c990e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4f36430b669c1ba9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c002d60b1115d3a06 (Sum.elim (Option.elim · 8 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]).get) ([9, 10, 11]).get) false (by decide) (by decide) (by exact @c84ad4a83a4370cd5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2702e54a22874d7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb5471ecfae46ca7c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c302fbea7c1c413bd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2e3d3b74d08aa591) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6591025ce125da1c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c704933b4ab8e0aa6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cec1b20fddc03b9c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @caa7c7488f9b65ddf) (by omega)

theorem s111r0t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cabe88978e7b0acd4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5c6f67bbd9bc8115) (by decide)

theorem s111r1t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cf42a83503839e6db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cfc7ec484345ebfeb) (by decide)

theorem s111r2t1 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c559dd1da36ac13c9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca7d016159d4d6ed3) (by decide)

theorem s111r0t2 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c4142b01ac150c625 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4713a21ede1d2186) (by decide)

theorem s112pruned (j e : ℕ) (small : 12+j<22) (enough : s112coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7d3793fbc659d49c) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce28ea31201928f2f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce58f5ce0670e50f5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cae3e1683a18cdc5e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c00420e958f9d7f69) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf938062c51a7ef17 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c03d60fedc66be420) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb82bec9dae1edb59 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cbea6b802df2e5f7c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c00c65e0261e2ef58 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cc15f240893899577) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd82d521435d21dcb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c6f133cda83035581) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0d243a149c99502b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c3ede62618dd2d035) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cda5b97942b40c792 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cf1c9d26e78f28605) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c92ed2cf522ad4301 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c81a790a4a695089c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce96243a0f2a7a978 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c6d21a55abdd740e0) (by omega)

theorem s112r0t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c41a1000158cb117f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cea996432039f6648) (by decide)

theorem s112r1t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 1 0) 31 :=
  SingleCatalog.placed _ ceaa92294f6ec9eb2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c1be55f1c983f620f) (by decide)

theorem s112r2t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c454bfccc3e1a2cd5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c22e1685bf384cdf0) (by decide)

theorem s112r3t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ca1dcc66d97d17094 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2ea0cabdd8941ba8) (by decide)

theorem s112r4t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 4 0) 37 :=
  SingleCatalog.placed _ ca60946e441ab857f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0f8731a852373e77) (by decide)

theorem c136692d522710474 : Universal (edge cecc49bcb97c55969) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge cecc49bcb97c55969))).get ([cebcabbe36e12a666, c6227bd74238f52e3] : List (PortOrder.Rule (edge cecc49bcb97c55969))).get 39 19 (by decide) (by decide) (by decide)

theorem c6cf097d62901b617 : Universal (edge cb7d7f0f6944ba2eb) 18 :=
  LeafCertificates.relabel cb7d7f0f6944ba2eb ce1075fb1c680f253 ([0, 8, 9, 10, 6, 5, 7, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @ca4714620f0e503cb) (by decide)

theorem s112r0t1 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cb4b3078ae56c1c2d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd453348355f6040f) (by decide)

theorem s112r1t1 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c7d7a0ddead0f4cb1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c07e645949e6576aa) (by decide)

theorem s112r2t1 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cd58f702047278011 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cba28c05289b7713c) (by decide)

theorem s112r3t1 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 3 1) 37 :=
  SingleCatalog.placed _ cb3dcbd5715825b66 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cd25d7890550aa4cb) (by decide)

noncomputable def c4074365dd6657488 : PortOrder.Rule (edge c2762b6f41fb53e79) :=
  PortOrder.labelled c2762b6f41fb53e79 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6e2ea9455862aba9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c6e2ea9455862aba9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c178a7f2f4ebfba40) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2762b6f41fb53e79.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6e2ea9455862aba9 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s112r0t2 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c9ef2482f3e957ffb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf48c16bbe24c851a) (by decide)

theorem s112r1t2 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 1 2) 35 :=
  SingleCatalog.placed _ cd94f5ff24ab63e79 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c00290850ad0e1030) (by decide)

theorem s112r2t2 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c39a4a5434a810ec0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c051a6ec05822ba8a) (by decide)

theorem s112r0t3 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c3d7c243d0b4c2566 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cadc8768046cabf44) (by decide)

theorem s113pruned (j e : ℕ) (small : 12+j<20) (enough : s113coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7227072d43cd1b54) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1bffe8f9399f2c9d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c89291fa639d46f7c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c279004feed9e4eda (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ca605f10f297cea99) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c780cecd53f4f52 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca8b9f118f274d588) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41a1000158cb117f (Sum.elim (Option.elim · 8 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]).get) ([9, 10, 11]).get) false (by decide) (by decide) (by exact @cea996432039f6648) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1dbdcb21049f1c7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c6e4429508f92a153) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd4c571c90058bba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cb851f804826ec53d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceea13ce4c63ef0d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c03424ed239e3eab8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4b9acc1d2896a308 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4ac6274f8236cff1) (by omega)

def ced6507c347cb099d : Rule (edge c682f1facea390afc) :=
  labelled_rule c682f1facea390afc c954e685aae5d5e2e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c697ddfa5ba7b266f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc93237671178a3f8 : Universal (edge cfa603239dbae3dcb) 17 :=
  combine_pieces cfa603239dbae3dcb c7f2f4eedec5e40c4 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @c1e0de66f5f97b2d4) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cfb067fe14d75e720 : Rule (edge c046b958ad6df0052) :=
  labelled_rule c046b958ad6df0052 c9bcb503c3fd728f4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c66508b2582934ce7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c914ecee5e28d6aeb : Rule (edge c046b958ad6df0052) :=
  labelled_rule c046b958ad6df0052 c23c160a343dda29e c7227072d43cd1b54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cc3ccc5233f850896) (by decide) (by decide)

def c14064dfe2c063424 : Rule (edge ce2683d0fda22d0f7) :=
  labelled_rule ce2683d0fda22d0f7 c15b40da4115fd73b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c2cddb109455c2694) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb963f3cdf6a3b939 : Rule (edge ce2683d0fda22d0f7) :=
  labelled_rule ce2683d0fda22d0f7 c610b7f39ce6e06a1 c7227072d43cd1b54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @cc3ccc5233f850896) (by decide) (by decide)

def c6624ee71abdfcf63 : Rule (edge ccbddc4dba8d01723) :=
  labelled_rule ccbddc4dba8d01723 c9678b94c045c1ea3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cf4ba2da87b8766d6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfda1bec075b46241 : Rule (edge c1dcf4545b5c33f4e) :=
  labelled_rule c1dcf4545b5c33f4e c333a878e83ea8d96 cd87bd5ec55487cf9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c8dcc49e1d01c66fd) (by decide) (by decide)

def c51810f48bad84355 : Rule (edge ccbddc4dba8d01723) :=
  labelled_rule ccbddc4dba8d01723 c8fc51f7eb37c7936 c7227072d43cd1b54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @cc3ccc5233f850896) (by decide) (by decide)

theorem s113r0t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 0 1) 31 :=
  SingleCatalog.placed _ cd3eebc1e3aac427b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c0e5e9e4da3b21213) (by decide)

theorem s113r1t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 1 1) 33 :=
  SingleCatalog.placed _ c71cb187d940cae8b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca12e6fe520430f81) (by decide)

theorem s113r2t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c3c8c841f33b95701 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce0b0b560110c0a76) (by decide)

theorem s113r0t2 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 0 2) 33 :=
  SingleCatalog.placed _ c34c3a4e7a0ef2933 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c77ad7f775fa51d8e) (by decide)

theorem s114pruned (j e : ℕ) (small : 12+j<20) (enough : s114coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7227072d43cd1b54) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1bffe8f9399f2c9d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c89291fa639d46f7c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c279004feed9e4eda (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ca605f10f297cea99) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c780cecd53f4f52 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ca8b9f118f274d588) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41a1000158cb117f (Sum.elim (Option.elim · 8 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]).get) ([9, 10, 11]).get) false (by decide) (by decide) (by exact @cea996432039f6648) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1dbdcb21049f1c7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c6e4429508f92a153) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfd4c571c90058bba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cb851f804826ec53d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceea13ce4c63ef0d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c03424ed239e3eab8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4b9acc1d2896a308 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4ac6274f8236cff1) (by omega)

theorem s114r0t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cd3eebc1e3aac427b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c0e5e9e4da3b21213) (by decide)

theorem s114r1t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c71cb187d940cae8b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca12e6fe520430f81) (by decide)

theorem s114r2t1 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c3c8c841f33b95701 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce0b0b560110c0a76) (by decide)

theorem s114r0t2 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c34c3a4e7a0ef2933 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c77ad7f775fa51d8e) (by decide)

theorem s115pruned (j e : ℕ) (small : 12+j<22) (enough : s115coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c580575306a20aebe) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6a350c3e5cfe87e2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c0a7b699ebf0242c1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c90d3c0c656595555 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c51aefa4ea9978c93) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4518e2b6c00ca9eb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4c09d90c4df6c873) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c293fb8429b6f386a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c2fbf222136c4038b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc3cf2ba6198cd948 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cdef6075c4c7a6161) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8fc027025e3ddebe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c8354189fca67db96) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdd6ab113fb6047b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf71430760dfa4e1b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1daafc04638c91e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c76a9c2c39615f0d4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca34e27330770ff79 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd389d1f75cca14fe) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c08f5a3ce9f67f257 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c7a3f4b2d04504b43) (by omega)

theorem s115r0t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c1544a59d58b56272 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb8207393f57582fd) (by decide)

theorem s115r1t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cea359cfd37482a3b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c1ebde447582e531b) (by decide)

theorem s115r2t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c673fff120bb3a9f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ce73a7ec5ebc9799b) (by decide)

theorem s115r3t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ceeb38010a9862a73 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1e5fd12878dffc3d) (by decide)

theorem s115r4t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cf7bd692f27dcc8e8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c622f660aee7c5715) (by decide)

theorem c708c8a84266abc1d : Universal (edge c292016168a2c29c8) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c292016168a2c29c8))).get ([c3f07935b33ce67f6, c331cfb0d0f889569] : List (PortOrder.Rule (edge c292016168a2c29c8))).get 39 19 (by decide) (by decide) (by decide)

theorem cf32927e80fc57363 : Universal (edge cb89538c58e2da476) 18 :=
  LeafCertificates.relabel cb89538c58e2da476 c63aa66a982e9324e ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c7df811c83217aaab) (by decide)

theorem s115r0t1 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c27ad5152b96c8df4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c8a6eea03c6185165) (by decide)

theorem s115r1t1 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 1 1) 33 :=
  SingleCatalog.placed _ ce1232f0c84d7eea3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc263b9f22414654d) (by decide)

theorem s115r2t1 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 2 1) 35 :=
  SingleCatalog.placed _ ce81fff17a57676bd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c9886a4abd67e0504) (by decide)

theorem s115r3t1 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c51ad7fbe80b3f230 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ccb2aaa42f8450540) (by decide)

noncomputable def c12b246dbf42c32ff : PortOrder.Rule (edge c62bae15cadbba54e) :=
  PortOrder.labelled c62bae15cadbba54e (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e9f5c5baa3afc8f c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7e9f5c5baa3afc8f c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cdcf455c7162b8984) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c62bae15cadbba54e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7e9f5c5baa3afc8f c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s115r0t2 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c7ea9ad12948a0992 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c771701d278375738) (by decide)

theorem s115r1t2 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 1 2) 35 :=
  SingleCatalog.placed _ cd769c8d1acd7e770 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ccde68e1cc95dc843) (by decide)

theorem s115r2t2 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 2 2) 37 :=
  SingleCatalog.placed _ cd2d252671ab4d7b4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cfb4bf34222a19dc7) (by decide)

theorem s115r0t3 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 0 3) 35 :=
  SingleCatalog.placed _ ca8655fbda6be9180 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c293f8615d605075e) (by decide)

theorem c7b10dfba45fc91f1 : Universal (edge cc85822e165b0039d) 30 :=
  LeafCertificates.relabel cc85822e165b0039d c1544a59d58b56272 ([8, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 9, 10, 11]).get false (by decide) (by decide) (by exact @cb8207393f57582fd) (by decide)

def c5e345df23ce0ce82 : Rule (edge c23db4e21bb41200c) :=
  labelled_rule c23db4e21bb41200c cb68b61fea7ac213e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c070b581dcc7cd586) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd8adae886129c960 : Rule (edge cb7e1d8f2e9bb3598) :=
  labelled_rule cb7e1d8f2e9bb3598 cc36e7ec469c8ce58 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c241b1e250cba37a1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf719e12bbee84525 : Universal (edge ce8a930399b27cd17) 17 :=
  combine_pieces ce8a930399b27cd17 c7f2f4eedec5e40c4 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @c1e0de66f5f97b2d4) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def ccc7ed6fc66d64486 : Rule (edge c37a6a85b439e94e4) :=
  labelled_rule c37a6a85b439e94e4 c7c56ff812dce004e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c920568e0b0003a79) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c09242a01cbe6794a : Rule (edge cafdaa3fba1523bf6) :=
  labelled_rule cafdaa3fba1523bf6 c174aceab3f781c84 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c68a707cd42935da3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c75cbde9a3caa38a1 : Universal (edge c6bccbbe8aca69713) 14 :=
  LeafCertificates.relabel c6bccbbe8aca69713 c2a170f378c25928b ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c7a1c049247166a39) (by decide)

def c72612ad116cc95f5 : Rule (edge c772966177a40fc07) :=
  labelled_rule c772966177a40fc07 c333a878e83ea8d96 c4a1358a9acced07f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @ccac1476b6186734f) (by decide) (by decide)

theorem c15953b5bea4af2b6 : Universal (edge c3f90e546cd44a592) 15 :=
  LeafCertificates.relabel c3f90e546cd44a592 c41c7d4b93892be70 ([0, 10, 9, 5, 6, 7, 8, 1, 2, 3, 4, 11]).get false (by decide) (by decide) (by exact @c1796d2d6ef14c6e8) (by decide)

theorem cdf40e5b681b08c19 : Universal (edge cc004f38c12b9dcd3) 19 :=
  combine_pieces cc004f38c12b9dcd3 c960e560614157338 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @cf31f9fa67d7a8af5) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cd2cb8b052aa1f57e : Rule (edge c9a9ab639e6a91a08) :=
  labelled_rule c9a9ab639e6a91a08 c333a878e83ea8d96 c4fa8413019d93e59 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c3b59f5453347186c) (by decide) (by decide)

def c1b5afc169cdc063c : Rule (edge c7674524bfe904b4f) :=
  labelled_rule c7674524bfe904b4f c333a878e83ea8d96 ccfe4a13144f1627c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c891eaf7655915b29) (by decide) (by decide)

def c9d16037277a97f67 : Rule (edge cd4640ae04deffe64) :=
  labelled_rule cd4640ae04deffe64 c506505ea77394bb5 ca69f189206b8888b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c98b437cf9e4a9d5d) (by decide) (by decide)

theorem s118pruned (j e : ℕ) (small : 12+j<22) (enough : s118coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cd4640ae04deffe64) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfca8498dfd23eff6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c8bdd212d0fff78aa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0c051f43ec7f2cb0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c5fe630fae34e35e5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc8036c6907187f91 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c1fd673d42827fb25) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5fd32b73282f0ab4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c1b828326a56d83d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c342b600deb1975ba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c15f2e0802fead2ec) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c42d640bd8b40706b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cb394bd65805a1275) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce4c50454ca4ca2a7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cc4f78c31ebab7fd1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c212e3827ff432f3f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5ffa032d27a263b6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6851d570041d049e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c390c6a2dfbf7bbe1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c43f0ace5cc163fdf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c64dfc4dcd3a68ad7) (by omega)

theorem s118r0t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c6a1b9a36ef085ae1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cc75706d8c04cd9ea) (by decide)

theorem s118r1t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cdba959febdba7b40 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cb54fd44c65d91fe8) (by decide)

theorem s118r2t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c2dcad6a12c403055 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4b011b63156e8304) (by decide)

theorem s118r3t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c368ec299e53aa12f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c3353a18cd88a2a6f) (by decide)

theorem s118r4t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c015fd325d38eaf6b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cacc5dc7d3dccf3ac) (by decide)

theorem ca4b95cd5ea1a7328 : Universal (edge c71f2298d0fbe79b2) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c71f2298d0fbe79b2))).get ([c6efbd79680a39767, cc779f946b7720748] : List (PortOrder.Rule (edge c71f2298d0fbe79b2))).get 39 19 (by decide) (by decide) (by decide)

theorem cf782d5ad6ed69710 : Universal (edge c473e153c8f64cfbb) 18 :=
  LeafCertificates.relabel c473e153c8f64cfbb c20cbb2dbb86454f0 ([2, 1, 3, 4, 0, 9, 10, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16]).get false (by decide) (by decide) (by exact @c02767639024669eb) (by decide)

theorem s118r0t1 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cbbd100ca5a0cf24f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c14a259eb0f2effa9) (by decide)

theorem s118r1t1 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cd867560336ad5946 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cb41d93f655a85dc0) (by decide)

theorem s118r2t1 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c8d5c6ffd1e9e23cf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c0779c2419ba8319e) (by decide)

theorem s118r3t1 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 3 1) 37 :=
  SingleCatalog.placed _ ce416d0b553d2cb2d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c509736682a99416b) (by decide)

noncomputable def c60c09ada838ee6c5 : PortOrder.Rule (edge cb34c21d190dfeaa5) :=
  PortOrder.labelled cb34c21d190dfeaa5 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0fbfa6560d370da3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c0fbfa6560d370da3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @caee72bb9e12aa121) (by exact @c7227043c9b76d235))
    c276e601adbcdbb45 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb34c21d190dfeaa5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c0fbfa6560d370da3 c506505ea77394bb5) p)) (c276e601adbcdbb45 e.1) (c276e601adbcdbb45 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s118r0t2 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c948d408f09d69457 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ceaebd29cdc9f4c22) (by decide)

theorem s118r1t2 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c3a03b6f6a4ddfb6a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c5b9dc2ad9d0ee5bf) (by decide)

theorem s118r2t2 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c3afe4ba6184f970c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cccb9210dea3f64e7) (by decide)

theorem s118r0t3 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 0 3) 35 :=
  SingleCatalog.placed _ ce8384bc302da5a79 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c56a816ad6aaf6b09) (by decide)

def c2c1bec48d5678a09 : Rule (edge c6c6fa84e83e4328a) :=
  labelled_rule c6c6fa84e83e4328a c36a4d4a55ef1598a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cecf8835f295e6432) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca3120114cf6421b4 : Rule (edge cd8f6dd0342e57260) :=
  labelled_rule cd8f6dd0342e57260 c8b5f5c226e06da62 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c6883f2553552c101) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cef2be09ab41efe8a : Rule (edge cadb4365fd9133e32) :=
  labelled_rule cadb4365fd9133e32 cd3918bb4daf5fcb1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c75ee3e155ddec504) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4becf29ef83a318b : Rule (edge cfaf14cdfc904dffc) :=
  labelled_rule cfaf14cdfc904dffc ce9e47d2e613acbf9 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c93d7919058171521) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5ebc4ff857464b5c : Rule (edge c08edbf73b2c6f117) :=
  labelled_rule c08edbf73b2c6f117 ce0da7a33633f841c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c4e84145613d3bf28) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8ed3aefce17689a3 : Rule (edge cfe085e63ef0845d1) :=
  labelled_rule cfe085e63ef0845d1 c27b34e1e71ad65c4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c00480e00561e2c3c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc4209db4f7ee1a03 : Universal (edge c0d8d3894c75d29ce) 18 :=
  combine_pieces c0d8d3894c75d29ce cff0e4ea03c999948 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @cd58846edaaf450d8) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c92870f2a9758f27a : Rule (edge c42c237478548f5f9) :=
  labelled_rule c42c237478548f5f9 cbaf39bd88c9d73cd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c9ebb5667a1eb952c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c776590ea1dce903e : Rule (edge c40165edaf0d0cdf8) :=
  labelled_rule c40165edaf0d0cdf8 c333a878e83ea8d96 c4407e5197d0b8090 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c58afd11ba5791682) (by decide) (by decide)

def c36eba5c7220f0fcd : Rule (edge c31eb67eb996a70ae) :=
  labelled_rule c31eb67eb996a70ae c333a878e83ea8d96 c147ff79bb84de2cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @ce3395f39660eced5) (by decide) (by decide)

theorem c707a6446591cb88b : Universal (edge c3c28d6a26825ec41) 13 :=
  ScoreSeed.by_scores ([c3447196f9c955944, c6e045d568f36c3b2, cd6d6cc3887540163] : List (Rule (edge c3c28d6a26825ec41))).get 13 4 6 (by decide) c1e187cf11e40ded7

theorem c070fb43795fdc373 : Universal (edge c382e9dad7222949c) 30 :=
  LeafCertificates.relabel c382e9dad7222949c c6a1b9a36ef085ae1 ([8, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 9, 10, 11]).get false (by decide) (by decide) (by exact @cc75706d8c04cd9ea) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

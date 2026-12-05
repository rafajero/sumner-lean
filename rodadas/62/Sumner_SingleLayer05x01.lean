import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c0eee76c05db4f718 : Rule (edge c824cf30cbddc456e) :=
  labelled_rule c824cf30cbddc456e c4038fb9b25c265fd cebf50709b8bfecf7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 19 (by exact @cc08c759421f57f75) (by exact @c06e3ded91fac01ac) (by decide) (by decide)

def c6cb566c13e484e13 : Rule (edge cf4a17475eba0dd7c) :=
  labelled_rule cf4a17475eba0dd7c c77c92310b272d000 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c80b30104c79e791c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf1a7186232bbeb89 : Rule (edge c5a82fd754ddec8d5) :=
  labelled_rule c5a82fd754ddec8d5 c506505ea77394bb5 c083a6ef82af866bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c2b7c0232e4337a2b) (by decide) (by decide)

def ce83c164ee899ac29 : Rule (edge cc48aa8d368a5d3a6) :=
  labelled_rule cc48aa8d368a5d3a6 c506505ea77394bb5 cd50f6dae879f4de5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @caf3c2f7d500c7960) (by decide) (by decide)

theorem s28pruned (j e : ℕ) (small : 12+j<20) (enough : s28coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c124b9397d1f11647) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5edbdb8126376f66 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c85b01451df7cc340) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cada350c8dbb1b0d3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb6e58ab1ad59058f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca3d9a3acef6d5321 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cebed92d53e54b8c6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c84c551679c009659 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9a21b646323ec94b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c29bfc6d15aa80245 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cfc85cf64e3716d72) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c8551ce28e8edf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c87ba832cf1de2142) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c87be5774dd47fd74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c62acc41bdb900be3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8019f1c1a946d47c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5a27dca959afaf21) (by omega)

theorem c6bda1124e00a2061 : Universal (edge c834b0d2521586d31) 17 :=
  LeafCertificates.relabel c834b0d2521586d31 c94a32a1f616cabde ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @cbd4eb5e3bb324054) (by decide)

theorem c383b52e3e7b10f4f : Universal (edge c37a3f7a4002dc987) 22 :=
  combine_pieces c37a3f7a4002dc987 c137c3d1defa85124 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @ca6a7f4c781953203) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c6ebbd482c5335f7e : Universal (edge c96a4c29b3c8592a4) 21 :=
  LeafCertificates.relabel c96a4c29b3c8592a4 c12bc9d2d51907628 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @c1b896601ace80f67) (by decide)

theorem ceeceb0b26f18b105 : Universal (edge c735342d732d905db) 20 :=
  combine_pieces c735342d732d905db cbf76e667269d76fc c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    15 10 (by exact @c08e29f091a613355) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def ce038769f64fc3c11 : Rule (edge c6a8d4e4b2a60319b) :=
  labelled_rule c6a8d4e4b2a60319b c506505ea77394bb5 c226398e8e5367626 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce6388f3d197d8f90) (by decide) (by decide)

def cfda484f02804e2c3 : Rule (edge c4925931941876c50) :=
  labelled_rule c4925931941876c50 c506505ea77394bb5 c093a7faa799465fb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c3616af7c597ae935) (by decide) (by decide)

theorem c8a11c51ba5a6c264 : Universal (edge cd006e57af613364c) 22 :=
  combine_pieces cd006e57af613364c c78b17c231252a4ca c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @c5332f1af97a4cd8d) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c18578677a279f846 : Rule (edge c767533bf655ec19e) :=
  labelled_rule c767533bf655ec19e c506505ea77394bb5 ca215b1737f4acf0f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c2f9bd664a88e0f6e) (by decide) (by decide)

theorem s29pruned (j e : ℕ) (small : 12+j<20) (enough : s29coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c124b9397d1f11647) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5edbdb8126376f66 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c85b01451df7cc340) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cada350c8dbb1b0d3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb6e58ab1ad59058f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca3d9a3acef6d5321 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cebed92d53e54b8c6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c84c551679c009659 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9a21b646323ec94b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c29bfc6d15aa80245 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cfc85cf64e3716d72) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9c8551ce28e8edf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c87ba832cf1de2142) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c87be5774dd47fd74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c62acc41bdb900be3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8019f1c1a946d47c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5a27dca959afaf21) (by omega)

theorem s30pruned (j e : ℕ) (small : 12+j<22) (enough : s30coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c339d8496bcfa9d55) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf2af0047e197f9e1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbcc09f13c332b67b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c67341e5c09c303db (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb7c7a37120def016) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca27722adf5c73275 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc5b8fdb5746fcbab) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb89cb43dfd30dad (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c62b989dd49271f33) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf248acf7dec1443b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cd7d86b12d1b882f3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0e152eb4881c65e1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c4908ba7aadf52dde) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf0e2b1895dce59e5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c474776df8ab5c6cd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8a25e66a83ae74d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c6541efe334cc6a22) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2d1b0208823301b3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c1b6417866bdafbb0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf54ec7a8428eb334 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c7f594cd793129433) (by omega)

theorem c88c7557a4e359f03 : Universal (edge c9a2f05b087a0f332) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9a2f05b087a0f332))).get ([c8d1fa9cd5429a1c4, cdeb504fd15f76977] : List (PortOrder.Rule (edge c9a2f05b087a0f332))).get 29 14 (by decide) (by decide) (by decide)

theorem s30r1t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c231eb590c84a362b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c63bfeff927b66930) (by decide)

def ccade3f74cb3b87f4 : Rule (edge c8fe1cb693f1cb9f1) :=
  labelled_rule c8fe1cb693f1cb9f1 c9b5de295c85d3b2b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @ca1adb24dde720514) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cbed6814aaeb1795a : Universal (edge c0e9b2fec2a2f1403) 19 :=
  by_window ([cb70e4776aafba409, c44a525c12f25e99c] : List (Rule (edge c0e9b2fec2a2f1403))).get 19 8 0 (by decide) (by decide)

def c40853185dc4e4324 : Rule (edge cffb7e3cb6ad4bf2c) :=
  labelled_rule cffb7e3cb6ad4bf2c c506505ea77394bb5 c65e432f5b27e89d3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc2f4dbc69d033e5c) (by decide) (by decide)

theorem cebc70263b244901e : Universal (edge c6bcb3ebbcc0b1d2e) 23 :=
  combine_pieces c6bcb3ebbcc0b1d2e c1af6b6894d859906 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 10 (by exact @c41a2f4dd8e56ce96) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c1ae45e67146e5024 : Rule (edge cffb7e3cb6ad4bf2c) :=
  labelled_rule cffb7e3cb6ad4bf2c c6b1bdd0f748a0ec5 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @ca586669fc9d7a38a) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c03a94aa0518bb6cf : Rule (edge ce79217ca34e5e2b6) :=
  labelled_rule ce79217ca34e5e2b6 c506505ea77394bb5 ce789572aa61c550a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c37ac6176c13912e5) (by decide) (by decide)

theorem cddbe875a72e88c07 : Universal (edge ce888f3cafea04c84) 24 :=
  combine_pieces ce888f3cafea04c84 c6f1bb928ec8a7835 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 10 (by exact @cdc9c453805c103f2) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c3cf8fe2e14850c65 : Rule (edge ce79217ca34e5e2b6) :=
  labelled_rule ce79217ca34e5e2b6 c6b1bdd0f748a0ec5 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    22 8 (by exact @ca586669fc9d7a38a) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def c6adcef218f29cc8c : Rule (edge cc7a67001303af2b4) :=
  labelled_rule cc7a67001303af2b4 c506505ea77394bb5 c3ec71ecbd64e4b4e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c4c5820b0d25fc102) (by decide) (by decide)

def c9c0baf7fe1883248 : Rule (edge c1d0a5ce3e737cf8a) :=
  labelled_rule c1d0a5ce3e737cf8a c506505ea77394bb5 c3cb0f03747ddd622 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cf34847fea0ae64ef) (by decide) (by decide)

def c4b781f41ee0e6b80 : Rule (edge cc7a67001303af2b4) :=
  labelled_rule cc7a67001303af2b4 c6b1bdd0f748a0ec5 c24ffee5d32aab04e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    22 9 (by exact @ca586669fc9d7a38a) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem cba61f09a138b55d1 : Universal (edge cc57efa02fdb0d43f) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc57efa02fdb0d43f))).get ([cbe5ae30503b3e922, c9400f982e7b9bc09] : List (PortOrder.Rule (edge cc57efa02fdb0d43f))).get 31 15 (by decide) (by decide) (by decide)

theorem c6f116ab93e267c5e : Universal (edge c0a8086ac1dac5b92) 12 :=
  LeafCertificates.relabel c0a8086ac1dac5b92 c5b79eab7a3856bc0 ([0, 1, 2, 4, 5, 6, 8, 9, 10, 3, 7]).get true (by decide) (by decide) (by exact @cad0164360c951862) (by decide)

def c6cb7f1f912907c0f : Rule (edge cf32c52efb5c20e25) :=
  labelled_rule cf32c52efb5c20e25 c643c9b61c9043a2c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c3266f382f1f8d26b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7d81221db4b075f1 : Rule (edge cf7b4b187cddf0585) :=
  labelled_rule cf7b4b187cddf0585 c506505ea77394bb5 c58e50df9ff0f0267 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cae0ab5ac5d0660ca) (by decide) (by decide)

theorem c1730727bd9848bef : Universal (edge c155168cf10682b89) 22 :=
  combine_pieces c155168cf10682b89 c86536681be136e83 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    18 10 (by exact @ce23b89973b12c464) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c5c681cdd1542337e : Rule (edge cf77ca607f9d2a3b9) :=
  labelled_rule cf77ca607f9d2a3b9 c506505ea77394bb5 c5c8580fe16846e81 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cee8214416e1dd696) (by decide) (by decide)

def ce473d24e9d0fd336 : Rule (edge ca2fe92346e638599) :=
  labelled_rule ca2fe92346e638599 c955f8152a3acb1bb c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @c299df99845e0f053) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cbdee13e8bd55188d : Universal (edge ca4f1d4bdece65406) 22 :=
  combine_pieces ca4f1d4bdece65406 c6b1bdd0f748a0ec5 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @ca586669fc9d7a38a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cfb902488ed68b829 : Universal (edge cc7608ce4d0845e79) 22 :=
  combine_pieces cc7608ce4d0845e79 c45878e41f39967e3 ca956919c07c026e3 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @c49039ac3cd01a810) (by exact @cecc4e319c7c30ec2) (by decide) (by decide)

theorem cf48283a960f82dd3 : Universal (edge c82b7407b93019569) 15 :=
  combine_pieces c82b7407b93019569 c45878e41f39967e3 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 6 (by exact @c49039ac3cd01a810) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c0c9c1c051b607917 : Universal (edge c355e48db3eee35cb) 18 :=
  combine_pieces c355e48db3eee35cb c6a59c175ceb04d72 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 6 (by exact @ced848a93a0f1b78c) (by exact @c7997240998929960) (by decide) (by decide)

theorem c3f10d30d3ec05688 : Universal (edge c0bafb197db550891) 21 :=
  combine_pieces c0bafb197db550891 c13151334f98b1fe8 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 10 (by exact @c8d6bdb41bb1cba03) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

theorem c9efe4cd265c3677a : Universal (edge c9150b05f346f9931) 19 :=
  combine_pieces c9150b05f346f9931 cdcc89cca5731722e cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12]).get
    19 6 (by exact @c467ecf2b4bc8ac12) (by exact @c7997240998929960) (by decide) (by decide)

theorem c080a11b229788f36 : Universal (edge c3e3224a556142756) 22 :=
  combine_pieces c3e3224a556142756 cfbcde392ea6227e4 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    17 10 (by exact @cbe823771c9c188f3) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c5255880ab52a9256 : Rule (edge c7ccd9bfd75cee5a8) :=
  labelled_rule c7ccd9bfd75cee5a8 c506505ea77394bb5 cfc48c259340e540d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc4f96e535a102899) (by decide) (by decide)

def c8f6df749acb9fa8d : Rule (edge ce37c9c1d01647fd3) :=
  labelled_rule ce37c9c1d01647fd3 c83eacbf8fa8b601e c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 0 (by exact @cdadaac57e7ad8f9d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c72e346191ae13c86 : Universal (edge c8e84ac8037ec7b48) 22 :=
  combine_pieces c8e84ac8037ec7b48 c6b1bdd0f748a0ec5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @ca586669fc9d7a38a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cf7ff53d06c7a0a8e : Universal (edge ce94d505594324843) 16 :=
  by_window ([c4dd06741cc737541, c5e72e65e60adf5a5] : List (Rule (edge ce94d505594324843))).get 16 8 0 (by decide) (by decide)

theorem s31pruned (j e : ℕ) (small : 12+j<21) (enough : s31coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c35741875202b3598) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce668605b8624bedd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce528f87d80322b50) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb66478ac95ca7196 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cfaee31fc9422acbf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb837fb432a14bcc3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4c9427d21fe5ccfc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4cb8f9cd28ed5788 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdb04df29df48b877) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf81291807480fed2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c84df80b318e76c83) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cde3666eaa5470aad (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c0b11ee23abbd4d49) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf38973347c0dcee9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c231d7724de3aba0c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a85c85874555288 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0518e3f9c6d20012) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc0d8a1ac9799b0dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ca5f3ca3c5984ca3c) (by omega)

theorem s31r0t0 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 0 0) 29 :=
  SingleCatalog.placed _ ced6d5771dba5c9ca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c51ad48adb70fa2ed) (by decide)

theorem cb82d948534ba4544 : Universal (edge cf57d1efbdb61f8ed) 22 :=
  combine_pieces cf57d1efbdb61f8ed c332d6b7fb97ef923 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @c8bdb4db376abbcc8) (by exact @c23283b870e88006f) (by decide) (by decide)

def c98152df28cb16b51 : Rule (edge c8d9ea30a502935e2) :=
  labelled_rule c8d9ea30a502935e2 cc25be80fed7c130a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c9fbaf60c2a42ac20) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3fb4e2423cb26191 : Universal (edge c1163a38705ad976b) 19 :=
  combine_pieces c1163a38705ad976b cd81b5174337b8d6a ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    16 8 (by exact @c3b21f4f778a586b0) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem cf8ce7dc020be2b7a : Universal (edge c9b1cc3d97f830b19) 13 :=
  LeafCertificates.relabel c9b1cc3d97f830b19 c585c15bac3680d99 ([5, 0, 1, 2, 3, 4, 6, 7, 8]).get false (by decide) (by decide) (by exact @cf754926077ac1ba8) (by decide)

def c162c8545c670af2c : Rule (edge c99818d1ff75ac85b) :=
  labelled_rule c99818d1ff75ac85b c506505ea77394bb5 c9fc2d65054e422c2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c40fcf92103f42c14) (by decide) (by decide)

theorem cd4e54fbc847ad49e : Universal (edge c8b37cb758fec85a8) 22 :=
  LeafCertificates.relabel c8b37cb758fec85a8 c1af6b6894d859906 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @c41a2f4dd8e56ce96) (by decide)

theorem cb3ffb00a86442351 : Universal (edge c3c8f23944a11a396) 17 :=
  combine_pieces c3c8f23944a11a396 cc75d4a35d0cdd7f6 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @c2a80cc858f0d06cc) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c9ab741c3dc79a7cc : Universal (edge c340b7b0eaf39c449) 19 :=
  combine_pieces c340b7b0eaf39c449 ca37c15cde96c4db8 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @cc95cee23707ec548) (by exact @c23283b870e88006f) (by decide) (by decide)

def cd414f4c29826ec24 : Rule (edge ce0e10d5e90924ace) :=
  labelled_rule ce0e10d5e90924ace c8fc51f7eb37c7936 c35741875202b3598 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 21 (by exact @c9a42a21c55c730d0) (by exact @c60b2a683e6ca44d2) (by decide) (by decide)

theorem s31r0t1 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c94f67ea80fdb0922 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c82f788a3888f3784) (by decide)

theorem ce84d81049a395a36 : Universal (edge cd6965123fbbbdb1e) 19 :=
  combine_pieces cd6965123fbbbdb1e c7e0006af086a801f ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    16 8 (by exact @ce10812a6264598da) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def ccdb782a444bc00cd : Rule (edge c614cfc68f3872366) :=
  labelled_rule c614cfc68f3872366 c506505ea77394bb5 c5d3139418dd74f85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c047de0d3c0a23a31) (by decide) (by decide)

theorem c787623f1d4952622 : Universal (edge c0dcc7c0da8732274) 15 :=
  combine_pieces c0dcc7c0da8732274 c7f4fb879207c6c0d c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8]).get
    13 6 (by exact @c0b488238a08106d3) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c589fab6625081bc6 : Rule (edge cbbe9cbc310047960) :=
  labelled_rule cbbe9cbc310047960 cf36f18f74a2435c9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c6204b0b61ae93284) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c76e0253178118827 : Universal (edge ca3c42e4ee9e4c68c) 18 :=
  LeafCertificates.relabel ca3c42e4ee9e4c68c c86536681be136e83 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11]).get true (by decide) (by decide) (by exact @ce23b89973b12c464) (by decide)

theorem c68c7b4378bb67c63 : Universal (edge c48950417bd94af79) 15 :=
  by_window ([c5e09fea53c1d9787, c8c22746f211fe647] : List (Rule (edge c48950417bd94af79))).get 15 5 0 (by decide) (by decide)

theorem c70f771b619db6513 : Universal (edge cc81d72a1711bd08d) 16 :=
  combine_pieces cc81d72a1711bd08d cc6c244d77baa9118 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @ce8302b79428f7561) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem ce7e21e6cafc3d21e : Universal (edge cfe75e2a965f9f8cb) 17 :=
  combine_pieces cfe75e2a965f9f8cb cc30a472019852026 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 8 (by exact @cd72cbd08216746e5) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

theorem c9c30cb994db2333e : Universal (edge c93f72153cb94f978) 16 :=
  LeafCertificates.relabel c93f72153cb94f978 c13151334f98b1fe8 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10]).get true (by decide) (by decide) (by exact @c8d6bdb41bb1cba03) (by decide)

theorem cf5bcc19a1323d682 : Universal (edge c07670688523ca919) 14 :=
  by_window ([c3b9e98121469d984, c562c69fb3d62fe23] : List (Rule (edge c07670688523ca919))).get 14 1 6 (by decide) (by decide)

theorem c325c1b1376959eb2 : Universal (edge c6fd2eb157d4e3705) 17 :=
  LeafCertificates.relabel c6fd2eb157d4e3705 cfbcde392ea6227e4 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11]).get true (by decide) (by decide) (by exact @cbe823771c9c188f3) (by decide)

def cb863accebb9fdf90 : Rule (edge c49afa4eabbd4a0bf) :=
  labelled_rule c49afa4eabbd4a0bf c415624a2e3455dee c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr (.inr ()), .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @cf936d076de9ddb03) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c011d042ad0cedf24 : Universal (edge c63ab3e7fed651959) 11 :=
  by_window ([c7eb292a2ae2b4b2e, c944af4a41d7f2b08] : List (Rule (edge c63ab3e7fed651959))).get 11 1 5 (by decide) (by decide)

theorem c7bfd4e86596eae0e : Universal (edge c98c3db2704b36d3a) 30 :=
  LeafCertificates.relabel c98c3db2704b36d3a ced6d5771dba5c9ca ([2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 4, 5]).get false (by decide) (by decide) (by exact @c51ad48adb70fa2ed) (by decide)

def c2869f509394b535c : Rule (edge c852246c4f8abd88a) :=
  labelled_rule c852246c4f8abd88a cbe1bc80de43f45f8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c2deece0da221bd82) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdb4d185636e9359a : Rule (edge cb76a0407475f80c4) :=
  labelled_rule cb76a0407475f80c4 c4781a4657d72e7b6 c508d653cd5e97372 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @ccf718412b0931939) (by decide) (by decide)

def cc38aa3560bd8ef07 : Rule (edge c2bcec9a3c36cd604) :=
  labelled_rule c2bcec9a3c36cd604 c4781a4657d72e7b6 c6deb34c72f4d44b0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c0e5411f6241f4271) (by decide) (by decide)

def c0e71f7bd6ca0fa1a : Rule (edge c2bcec9a3c36cd604) :=
  labelled_rule c2bcec9a3c36cd604 c333a878e83ea8d96 c177950112456ca6a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @cde0f7044a07667dd) (by decide) (by decide)

theorem c271d2360f0a019bc : Universal (edge c0ed6469c8814d59b) 21 :=
  combine_pieces c0ed6469c8814d59b c12bc9d2d51907628 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 8 (by exact @c1b896601ace80f67) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c315253f2d7aed295 : Rule (edge c1a519ca8edad9e3a) :=
  labelled_rule c1a519ca8edad9e3a c8fc51f7eb37c7936 c8d0f2ac01a05a232 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c56c01b622d8b6879) (by decide) (by decide)

theorem c88c0e585da274625 : Universal (edge c8438445b97aa5b89) 25 :=
  combine_pieces c8438445b97aa5b89 c44a2e1bf24a6115a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 3 (by exact @ccf0c667bb164ecd8) (by exact @c23283b870e88006f) (by decide) (by decide)

def c22b2d057d2249918 : Rule (edge c75ecb4130a7052f0) :=
  labelled_rule c75ecb4130a7052f0 c4781a4657d72e7b6 ccc09112a4cd7843f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c23a1d5a5864b27cd) (by decide) (by decide)

theorem c0079b7bd686a78cb : Universal (edge cb425748fb4890963) 15 :=
  ScoreSeed.by_scores ([c18a67ef2501d1e7c, c158045c9a4b640b1, ce21b44d35f675607] : List (Rule (edge cb425748fb4890963))).get 15 6 7 (by decide) c904465d71bb0ad82

def cd92a66a275c0f310 : Rule (edge cade24f6746b50978) :=
  labelled_rule cade24f6746b50978 c6f868691dfe99801 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cb575cb34d30aebfd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce1856ab56db6709e : Universal (edge c561702f4ed7aeff9) 18 :=
  LeafCertificates.relabel c561702f4ed7aeff9 ccc09112a4cd7843f ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4]).get false (by decide) (by decide) (by exact @c23a1d5a5864b27cd) (by decide)

def cb2e1821a671b6783 : Rule (edge c46f56f645c7eaf74) :=
  labelled_rule c46f56f645c7eaf74 ca251e504a8c6f077 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cfd09a09b028b5fdb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbf58f9fec0d6a42a : Rule (edge c46f56f645c7eaf74) :=
  labelled_rule c46f56f645c7eaf74 c4781a4657d72e7b6 c298c6572174a3854 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @c4eca10ac70f8602b) (by decide) (by decide)

def c29326a01ea692fb9 : Rule (edge ce812bd8408ce6813) :=
  labelled_rule ce812bd8408ce6813 c4781a4657d72e7b6 c6b11695703b4b9da ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c1e7a953e36cab0f8) (by decide) (by decide)

def c3b349dd76f2111a5 : Rule (edge ce812bd8408ce6813) :=
  labelled_rule ce812bd8408ce6813 c333a878e83ea8d96 cc6c244d77baa9118 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @ce8302b79428f7561) (by decide) (by decide)

def c1a1d7a98cc73569e : Rule (edge cc18917a1ad2c5f17) :=
  labelled_rule cc18917a1ad2c5f17 cb1f7587a809a604b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c458327bab7fdaa50) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2112932ef3da0507 : Rule (edge cda3c8e7c3df8c05d) :=
  labelled_rule cda3c8e7c3df8c05d c506505ea77394bb5 c863927c1a0d2aaa2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cff5b51be7cf3b50c) (by decide) (by decide)

theorem c0c26879a84d394bb : Universal (edge c0b05aa3b96df34d5) 11 :=
  by_window ([cbe2632b2647e41df, cb6768793e7c85350] : List (Rule (edge c0b05aa3b96df34d5))).get 11 0 4 (by decide) (by decide)

theorem s34r0t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c2145639a844fd97b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c246a30fa9dd85a16) (by decide)

theorem s34r1t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c68cb637b25de4ff3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc1f8d0fb01c64d8a) (by decide)

def ccb49c641d499bf66 : Rule (edge c888aed8e1768119a) :=
  labelled_rule c888aed8e1768119a c506505ea77394bb5 cf3e40c8cbd50f5f6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce2b8a48d25ae5faf) (by decide) (by decide)

theorem caaf171dd6741a3ce : Universal (edge c37136000b37c90f1) 20 :=
  combine_pieces c37136000b37c90f1 c137c3d1defa85124 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @ca6a7f4c781953203) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c81d48cf987fc2780 : Universal (edge ccdb1d42109d40aee) 23 :=
  combine_pieces ccdb1d42109d40aee c1ade28b1c8fc1368 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 8 (by exact @cc4b16d3428af0e9b) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def ca70aebae53215791 : Rule (edge c41d359ba132bcc9e) :=
  labelled_rule c41d359ba132bcc9e c8dac7523d4a753b5 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    21 8 (by exact @ced9d1b6e9019eb54) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c6c82cb15a610a7f7 : Universal (edge cd03ebcd72e13749c) 18 :=
  combine_pieces cd03ebcd72e13749c cbf76e667269d76fc c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9]).get
    15 8 (by exact @c08e29f091a613355) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c667243c6e50ff194 : Rule (edge ccb79b217b5ab372b) :=
  labelled_rule ccb79b217b5ab372b c506505ea77394bb5 c7bbec32e0d0a1718 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9c53fc25183acd66) (by decide) (by decide)

theorem c944c5435b279647d : Universal (edge c6aef21bb4d7d1cf8) 20 :=
  combine_pieces c6aef21bb4d7d1cf8 c78b17c231252a4ca c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 8 (by exact @c5332f1af97a4cd8d) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c330d1f3eeef3c888 : Rule (edge ce134da8f0739bac8) :=
  labelled_rule ce134da8f0739bac8 c506505ea77394bb5 c2ba0fc164e09aa2d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1564519d4e1a1771) (by decide) (by decide)

theorem c2520423f3279299b : Universal (edge c46210527af71971b) 21 :=
  by_window ([c89e850b5f0d87294, cf844b1261c00c304] : List (Rule (edge c46210527af71971b))).get 21 0 6 (by decide) (by decide)

def c3f848e89de72fe51 : Rule (edge c99e69d01289e5170) :=
  labelled_rule c99e69d01289e5170 c506505ea77394bb5 c0d2eac7b9dac943a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c048a6e54eb5f3daa) (by decide) (by decide)

theorem s34r0t2 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 0 2) 33 :=
  SingleCatalog.placed _ c808292fa740beb1a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5852a055bd78a0a2) (by decide)

theorem s34r1t2 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 1 2) 35 :=
  SingleCatalog.placed _ c4324222dc680f01a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c44ec4a4043473516) (by decide)

theorem s35r0t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 0 0) 29 :=
  SingleCatalog.placed _ c2145639a844fd97b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c246a30fa9dd85a16) (by decide)

theorem s35r1t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 1 0) 31 :=
  SingleCatalog.placed _ c68cb637b25de4ff3 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc1f8d0fb01c64d8a) (by decide)

theorem s35r0t2 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 0 2) 33 :=
  SingleCatalog.placed _ c808292fa740beb1a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5852a055bd78a0a2) (by decide)

theorem s35r1t2 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 1 2) 35 :=
  SingleCatalog.placed _ c4324222dc680f01a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c44ec4a4043473516) (by decide)

theorem s36pruned (j e : ℕ) (small : 12+j<22) (enough : s36coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c982dcffe89ee5711) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce790f7197a42181e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cb4699008df56d1df) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cff9eb1795b45b874 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ceb83bce76603554c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c064b18c4081fb0b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ccda8dc6a6dea1ff9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8f065f7b3645997d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ce7280765b834c2ed) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac38c0e6ee933ed2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cd3afefaedff6c589) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c24674f8aa8c5b9df (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c37e275254712cbb9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbe09d27113865a01 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c97295f6c062c45ed) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd2c43d9398db73bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c84bddac6d7afb26a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6f604ab1a0d25275 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb83fc9ad8da63a28) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95948a23d8b88f52 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c0a7f788601c3295a) (by omega)

theorem s36r1t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c98b15649f596483e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cacb79400e19b8af0) (by decide)

def c3662f181f9aaaac9 : Rule (edge c2156f26585c789a3) :=
  labelled_rule c2156f26585c789a3 c202d9703cc3cdc20 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cf9abee8a140f630f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb88abe0150ee8392 : Universal (edge c898e54780edd4ab7) 22 :=
  combine_pieces c898e54780edd4ab7 c1af6b6894d859906 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 8 (by exact @c41a2f4dd8e56ce96) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem ce277a981ed156a4b : Universal (edge c2cb2d6ab982ca968) 24 :=
  combine_pieces c2cb2d6ab982ca968 c6f1bb928ec8a7835 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 8 (by exact @cdc9c453805c103f2) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c9b8306c2dbd04c46 : Universal (edge cf1a524e8f9747743) 22 :=
  LeafCertificates.relabel cf1a524e8f9747743 c982dcffe89ee5711 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cdd34b2d12163b14b) (by decide)

def cbdbfb3c50703eb64 : Rule (edge c6774589e04945057) :=
  labelled_rule c6774589e04945057 c506505ea77394bb5 c1252592d15a6063d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cc9fd134a26711cf8) (by decide) (by decide)

theorem s36r0t1 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 0 1) 31 :=
  SingleCatalog.placed _ c784d9745aa97b1af (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c70123b679632bb3a) (by decide)

def ca15ca1cae53bba30 : Rule (edge ca7baefac8e32bf24) :=
  labelled_rule ca7baefac8e32bf24 ca1c68129a9364503 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @ccc3b1eb01af1a6a9) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c726cfec9e8298e91 : Rule (edge ca7baefac8e32bf24) :=
  labelled_rule ca7baefac8e32bf24 c506505ea77394bb5 c50e7ecc820d4ab60 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cb0b5c20d2d823106) (by decide) (by decide)

theorem c3f399c101cc54d8d : Universal (edge c917eb4930b6a7da2) 20 :=
  combine_pieces c917eb4930b6a7da2 c86536681be136e83 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    18 8 (by exact @ce23b89973b12c464) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c77889cb81b32a8ac : Rule (edge c7157c27535ed5e62) :=
  labelled_rule c7157c27535ed5e62 c506505ea77394bb5 c8e711abc18806d44 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c49eb3064d91ca263) (by decide) (by decide)

def c71e16d16f262bc97 : Rule (edge cd78fb3c3064f2916) :=
  labelled_rule cd78fb3c3064f2916 c506505ea77394bb5 c80a537b8a091b9d9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c745ce5c9edc732de) (by decide) (by decide)

theorem c3f0cc47110c2294a : Universal (edge ca32d0baef0536b07) 22 :=
  combine_pieces ca32d0baef0536b07 c45878e41f39967e3 c7f06bc54320bc4a9 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 13 (by exact @c49039ac3cd01a810) (by exact @c653077d00159c1f4) (by decide) (by decide)

theorem c8fab4b0a17c4f18a : Universal (edge c0e99db7ed5f8a6b9) 19 :=
  combine_pieces c0e99db7ed5f8a6b9 c13151334f98b1fe8 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    16 8 (by exact @c8d6bdb41bb1cba03) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c0f9666f44f05f8df : Universal (edge c3ad074632ed51ab9) 20 :=
  combine_pieces c3ad074632ed51ab9 cfbcde392ea6227e4 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    17 8 (by exact @cbe823771c9c188f3) (by exact @ca50dab52ff141f32) (by decide) (by decide)

theorem c1088a8b8e84d8386 : Universal (edge c06a2b91609a8cedc) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c06a2b91609a8cedc))).get ([ccfba2f8f5c5b42ff, c57aefa2894ad34cd, cda863292dbc8bc08] : List (PortOrder.Rule (edge c06a2b91609a8cedc))).get 37 18 (by decide) (by decide) (by decide)

theorem c056838da812873fc : Universal (edge c5f37b9a302613d11) 14 :=
  combine_pieces c5f37b9a302613d11 c5ebfcd6d45ec0bfb ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @c72ea01229ed7a67b) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ca9304f1cc171c951 : Universal (edge c0d1fe7ba4e276842) 18 :=
  combine_pieces c0d1fe7ba4e276842 cffa103db2123e42a ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @c62f9716c9c4bbefe) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c7b74b6cc9316be50 : Universal (edge c08eb4ad1585acdd8) 22 :=
  combine_pieces c08eb4ad1585acdd8 c2d6961b5c239b585 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c526d44a8f70edf08) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c9045edcdbafc8ba1 : Universal (edge c9df92053e5f129de) 22 :=
  combine_pieces c9df92053e5f129de cc52507e4dfb74ac7 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 11 (by exact @cc3a22603c4938766) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c8f3f9e6a177f10cc : Universal (edge c5d58751e2af3cd45) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5d58751e2af3cd45))).get ([c146948eb1574bdb3] : List (PortOrder.Rule (edge c5d58751e2af3cd45))).get 42 21 (by decide) (by decide) (by decide)

def cf4bf83a89e6ce5f2 : Rule (edge c01fd8ededcf384ec) :=
  labelled_rule c01fd8ededcf384ec c506505ea77394bb5 c5c00eaf3fc9cca36 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c847320f3766e07c4) (by decide) (by decide)

def c9e47f0c6379bf56f : Rule (edge c8caa6e8fe3dc9524) :=
  labelled_rule c8caa6e8fe3dc9524 c506505ea77394bb5 c8518813f4755f472 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c1d2e94214e2f4355) (by decide) (by decide)

def c26584a6497395d25 : Rule (edge cb015b1cfe4849575) :=
  labelled_rule cb015b1cfe4849575 c506505ea77394bb5 c64d6a31b82f3053d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c92e53b86bd9cdc35) (by decide) (by decide)

theorem s37r3t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 3 0) 36 :=
  SingleCatalog.placed _ c98a3cbfa22b7804f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce4ae764cf0a0e8c2) (by decide)

theorem c0666b66a49c76f7e : Universal (edge c438a9aa0490153f3) 21 :=
  combine_pieces c438a9aa0490153f3 c64046fe089281e2f ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @cfc77554a3be13271) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c19acca1467b5c5c9 : Universal (edge c5b03f367555f2710) 25 :=
  combine_pieces c5b03f367555f2710 c8342a5b5df165946 cc75d4a35d0cdd7f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c9c1c655d7269af18) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

def c97487d48301068a1 : Rule (edge cb2615258f37055a9) :=
  labelled_rule cb2615258f37055a9 c8fc51f7eb37c7936 c2d6961b5c239b585 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c526d44a8f70edf08) (by decide) (by decide)

theorem c98208a2b1390a658 : Universal (edge c51fe8eb05e5fedac) 18 :=
  by_window ([ce2430ba1ec626283, cc8257725688e456f] : List (Rule (edge c51fe8eb05e5fedac))).get 18 8 0 (by decide) (by decide)

def cd482c33e27bf61b4 : Rule (edge c1dc70099777bb58c) :=
  labelled_rule c1dc70099777bb58c c506505ea77394bb5 c583c43f301c06fa4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c72f0869a01a0e5f9) (by decide) (by decide)

def c8063d8f2abb3ff43 : Rule (edge c1dc70099777bb58c) :=
  labelled_rule c1dc70099777bb58c c0ac2352b3caf5ecb c2d6961b5c239b585 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c526d44a8f70edf08) (by decide) (by decide)

theorem c55bdbdb829bdc10c : Universal (edge c39331cd282ba56d3) 18 :=
  combine_pieces c39331cd282ba56d3 c45ed36c5632d92ae c4781a4657d72e7b6 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 1 (by exact @c19b8117560ea3f80) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c456d49e1e2afdcd9 : Rule (edge c4cb480ca48370afe) :=
  labelled_rule c4cb480ca48370afe c506505ea77394bb5 c3425f5a777bbdc60 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @cdb59f36014a9d57d) (by decide) (by decide)

def caa4a6fe9b97f9ea9 : Rule (edge c4cb480ca48370afe) :=
  labelled_rule c4cb480ca48370afe c24ffee5d32aab04e c2d6961b5c239b585 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @c526d44a8f70edf08) (by decide) (by decide)

def caad45158dbb8a7fc : Rule (edge c2de7984790cc8f3e) :=
  labelled_rule c2de7984790cc8f3e c506505ea77394bb5 c740652ed3a8bcd23 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c92d14ad14836a51d) (by decide) (by decide)

def cb0c245bb9d23fe00 : Rule (edge c71cb3d2b7b30b9ce) :=
  labelled_rule c71cb3d2b7b30b9ce c506505ea77394bb5 c5a42c675fcb9e182 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c0b1471062353b395) (by decide) (by decide)

theorem s37r2t1 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 2 1) 36 :=
  SingleCatalog.placed _ ccd8ddf4ff26cae4b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cdeeb87083175e853) (by decide)

theorem c784f2a307ec657c8 : Universal (edge ca167fbee32dc25e0) 21 :=
  combine_pieces ca167fbee32dc25e0 cef5e15641f4e91c5 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c379047ed40c26075) (by exact @c68464053bd157197) (by decide) (by decide)

theorem c68793da21bc28035 : Universal (edge ca70ca9d3b1731862) 25 :=
  combine_pieces ca70ca9d3b1731862 c8342a5b5df165946 cc30a472019852026 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c9c1c655d7269af18) (by exact @cd72cbd08216746e5) (by decide) (by decide)

theorem caad8018d07dc7ac1 : Universal (edge c479ec6498e4e3554) 22 :=
  combine_pieces c479ec6498e4e3554 c2d6961b5c239b585 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c526d44a8f70edf08) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cb586422bb2a15f23 : Rule (edge cf9afa69724ed1c1d) :=
  labelled_rule cf9afa69724ed1c1d c549a4a394c169818 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 0 (by exact @ccfb4743ef289ca43) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf5c31fc9797ace12 : Rule (edge c6a104a79f1334dee) :=
  labelled_rule c6a104a79f1334dee c506505ea77394bb5 cdb93c52b379a5c64 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c266e2f2e37eefa9d) (by decide) (by decide)

def cc9b225211c4e59da : Rule (edge cfa556f3abea5571a) :=
  labelled_rule cfa556f3abea5571a c506505ea77394bb5 c6f9d98dda35a0651 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c9459db6f55538354) (by decide) (by decide)

theorem s37r1t2 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 1 2) 36 :=
  SingleCatalog.placed _ c6ebda6ba9afdb208 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cbbc5b041e82dbdb4) (by decide)

def c4767cb1dd5e576db : Rule (edge c9969e3f533dd1769) :=
  labelled_rule c9969e3f533dd1769 c440204a154c33d6c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c67e4b72daa25f1f9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c82af922871d16f2e : Universal (edge c24f6870cfdcc5b0c) 25 :=
  combine_pieces c24f6870cfdcc5b0c c8342a5b5df165946 cdac106a72b4a8fbf ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c9c1c655d7269af18) (by exact @ccadd728ca4a1a513) (by decide) (by decide)

theorem c18d5c430b921cbbb : Universal (edge caacdd80dd13daeee) 22 :=
  combine_pieces caacdd80dd13daeee c2d6961b5c239b585 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @c526d44a8f70edf08) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc0e665552eb71778 : Rule (edge c0f41c4ba3246f238) :=
  labelled_rule c0f41c4ba3246f238 c7e24bf6e546fb4ca c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c67844288a9886d91) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c53f3d74593301ea0 : Rule (edge c7df8c8389abae15e) :=
  labelled_rule c7df8c8389abae15e c457e1a1657add36a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @cb600e40204bf4739) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5e738d3f4f1fed52 : Rule (edge c73fd7d8dbb23476a) :=
  labelled_rule c73fd7d8dbb23476a c506505ea77394bb5 c0cc4524b0dd9899b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c4740a3aa175d3662) (by decide) (by decide)

theorem cf99e9723354afafa : Universal (edge cd7364251dd167401) 16 :=
  combine_pieces cd7364251dd167401 c5ebfcd6d45ec0bfb c7f26bb9220e70106 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 8 (by exact @c72ea01229ed7a67b) (by exact @ccc703347109a2ab0) (by decide) (by decide)

def c18d270b89ce0d42a : Rule (edge ce3791dfb46f8b5df) :=
  labelled_rule ce3791dfb46f8b5df c506505ea77394bb5 c32685a8c6e4e7e5f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cd2bf740a922c3b68) (by decide) (by decide)

theorem cba5abb2349f103b4 : Universal (edge c0362373c384342fa) 17 :=
  combine_pieces c0362373c384342fa c8bc0d90556870594 c5653410f4c615d03 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 7 (by exact @cdbf53b9c31dd04cb) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem c9fafa8cbcf6afbe1 : Universal (edge c2109c64437cdb6aa) 19 :=
  combine_pieces c2109c64437cdb6aa c8bc0d90556870594 c27f045482b4c24b2 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    16 9 (by exact @cdbf53b9c31dd04cb) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem c6f0cbb9e87a243f8 : Universal (edge cb6c55463b0f35f63) 21 :=
  combine_pieces cb6c55463b0f35f63 c8bc0d90556870594 c34c48e5c53b21761 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    16 11 (by exact @cdbf53b9c31dd04cb) (by exact @c4ce36e91b7f556f8) (by decide) (by decide)

theorem ce78b032b347533b0 : Universal (edge c722f2c7b60163d8a) 23 :=
  combine_pieces c722f2c7b60163d8a c8bc0d90556870594 c96c41e37559dd2b6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7]).get
    16 13 (by exact @cdbf53b9c31dd04cb) (by exact @cbc9e560ed3051062) (by decide) (by decide)

theorem c5c1327858133c184 : Universal (edge c11c36739d7459ffe) 21 :=
  combine_pieces c11c36739d7459ffe c64046fe089281e2f ced1eb3602a936f50 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @cfc77554a3be13271) (by exact @c5e0e7ff272e9a620) (by decide) (by decide)

theorem caf264717f20dcc93 : Universal (edge c62b7b83e00116584) 25 :=
  combine_pieces c62b7b83e00116584 c8bc0d90556870594 cc75d4a35d0cdd7f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    16 15 (by exact @cdbf53b9c31dd04cb) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

theorem c0a08ac97a94462f9 : Universal (edge cecc45c347efa17b8) 19 :=
  combine_pieces cecc45c347efa17b8 c8bc0d90556870594 c65e7cadb0bbe655b ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5]).get
    16 9 (by exact @cdbf53b9c31dd04cb) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c35f6fe9de5914dee : Universal (edge cdce0a9f68ad90f12) 21 :=
  combine_pieces cdce0a9f68ad90f12 c8bc0d90556870594 c16c79a23bb67a484 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    16 11 (by exact @cdbf53b9c31dd04cb) (by exact @c8fd761d728921ebc) (by decide) (by decide)

theorem c6450a465f0c40a63 : Universal (edge c6643648a067bb9fb) 23 :=
  combine_pieces c6643648a067bb9fb c8bc0d90556870594 c1e9a23e9944f1979 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7]).get
    16 13 (by exact @cdbf53b9c31dd04cb) (by exact @cc1895bc35dc55235) (by decide) (by decide)

theorem c617365b80d2a7ca1 : Universal (edge c3187f7f89bdb184f) 21 :=
  combine_pieces c3187f7f89bdb184f c8bc0d90556870594 c93b14bb413803bef ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6]).get
    16 11 (by exact @cdbf53b9c31dd04cb) (by exact @ca8cc91cba6c44042) (by decide) (by decide)

theorem cae1b13cf0e2199d8 : Universal (edge c929533b95520af77) 14 :=
  combine_pieces c929533b95520af77 c5ebfcd6d45ec0bfb caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 6 (by exact @c72ea01229ed7a67b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c551d1e87faee4c9d : Universal (edge c6393ae6ffb7c86ab) 18 :=
  combine_pieces c6393ae6ffb7c86ab cffa103db2123e42a caa9b670edd814cb1 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 6 (by exact @c62f9716c9c4bbefe) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cb30fbbe3ab580c6c : Universal (edge ca77dc88dc3d8dcc4) 22 :=
  combine_pieces ca77dc88dc3d8dcc4 c4ac4039edefebcb2 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @cc965c9300f7543f4) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c02fa851a6bf303f6 : Universal (edge c63a7c4835f0c2abb) 22 :=
  combine_pieces c63a7c4835f0c2abb cc52507e4dfb74ac7 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 11 (by exact @cc3a22603c4938766) (by exact @caebbbf057151104b) (by decide) (by decide)

noncomputable def cf2697a3fc397d9b7 : PortOrder.Rule (edge c6e8cb67a7235a050) :=
  PortOrder.labelled c6e8cb67a7235a050 (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 20 0) (PortOrder.four 0 20 20 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c6e13a180672fba1c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c6e13a180672fba1c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c83b9931f29b159cf) (by exact @c7227043c9b76d235))
    c7e7b126401922529 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6e8cb67a7235a050.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c6e13a180672fba1c c506505ea77394bb5) p)) (c7e7b126401922529 e.1) (c7e7b126401922529 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c13a0bb1f8a07eec6 : Rule (edge cf9bb9c57d77f7e2c) :=
  labelled_rule cf9bb9c57d77f7e2c c506505ea77394bb5 c660f064d6b3a1e01 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c84fdf754e2b41e9f) (by decide) (by decide)

def c10497552928ebe4d : Rule (edge c207cf4f78e1f61b4) :=
  labelled_rule c207cf4f78e1f61b4 c506505ea77394bb5 c89b865085425de49 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c2b312797720a0d24) (by decide) (by decide)

theorem c4163a736bf50e740 : Universal (edge c90e42c4a77debb4c) 20 :=
  combine_pieces c90e42c4a77debb4c c25f8c332428b7189 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @c4e521516e4dc1b38) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c03253783e09ed9b6 : Universal (edge c71a4604635dbc393) 21 :=
  combine_pieces c71a4604635dbc393 c9d0527cc4234469d c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c12c58f6e4326a317) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c4d4a53734c74386c : Universal (edge cb03314d57b28e51f) 21 :=
  combine_pieces cb03314d57b28e51f c64046fe089281e2f ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @cfc77554a3be13271) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c0d5579e94dbe04e0 : Universal (edge cbda428560399c205) 25 :=
  combine_pieces cbda428560399c205 cc704fa3caf3e1f15 cc75d4a35d0cdd7f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c95627e099e7fa4d5) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

def ce16be1f8ec91da82 : Rule (edge cbe62eb7125aa2ca5) :=
  labelled_rule cbe62eb7125aa2ca5 c8fc51f7eb37c7936 c4ac4039edefebcb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @cc965c9300f7543f4) (by decide) (by decide)

def ce096b3a2000e8cab : Rule (edge cb7677a9283a4c20d) :=
  labelled_rule cb7677a9283a4c20d c506505ea77394bb5 cc647ed26ea745084 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cb6518d0dbfd8c423) (by decide) (by decide)

def cb2fe6d384f9facf5 : Rule (edge cb7677a9283a4c20d) :=
  labelled_rule cb7677a9283a4c20d c0ac2352b3caf5ecb c4ac4039edefebcb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @cc965c9300f7543f4) (by decide) (by decide)

def c85ea33ab619204a8 : Rule (edge c89697c3b8de60a36) :=
  labelled_rule c89697c3b8de60a36 c506505ea77394bb5 c7b05f49b96c4abb5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @c8abcfdd4955fd0fd) (by decide) (by decide)

def c4e58ce8b2634514f : Rule (edge c89697c3b8de60a36) :=
  labelled_rule c89697c3b8de60a36 c24ffee5d32aab04e c4ac4039edefebcb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @cc965c9300f7543f4) (by decide) (by decide)

def cac8969c0e1c9e423 : Rule (edge c3adc3a51f5ef20b7) :=
  labelled_rule c3adc3a51f5ef20b7 c506505ea77394bb5 ca2a80f5eb13dc916 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cc86ff4f0c473f1c5) (by decide) (by decide)

theorem cbea145ad9d50682a : Universal (edge c9c96dc0178427c2a) 20 :=
  combine_pieces c9c96dc0178427c2a ca997ed49cf92c73f c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @c4aba687fc67afcc3) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c99800dcd9b857b85 : Universal (edge cd8f8eb9d37f1c952) 20 :=
  combine_pieces cd8f8eb9d37f1c952 c81be265d0fb9a0fa c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @cd227f8269cabff19) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cec89b8f91f927fad : Universal (edge c65e947ccdeaa7286) 21 :=
  combine_pieces c65e947ccdeaa7286 cef5e15641f4e91c5 ca5bec1138296904f ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @c379047ed40c26075) (by exact @caebbbf057151104b) (by decide) (by decide)

theorem c94d727f6f1accc77 : Universal (edge cc7052961680c87f5) 25 :=
  combine_pieces cc7052961680c87f5 cc704fa3caf3e1f15 cc30a472019852026 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c95627e099e7fa4d5) (by exact @cd72cbd08216746e5) (by decide) (by decide)

theorem c64c78cc746a962e1 : Universal (edge c5764b5eda9537ce7) 22 :=
  combine_pieces c5764b5eda9537ce7 c4ac4039edefebcb2 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @cc965c9300f7543f4) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c91347a019d1f7c25 : Rule (edge c2686d1a82310797c) :=
  labelled_rule c2686d1a82310797c c506505ea77394bb5 c5b269c875709d739 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c9fe44273dc019b1c) (by decide) (by decide)

theorem c53db589d628dc4bf : Universal (edge c9cabb513db3437f1) 20 :=
  by_window ([ca79a0ef6c77965b4, c1dac2d5fffe6f807] : List (Rule (edge c9cabb513db3437f1))).get 20 0 10 (by decide) (by decide)

def c93112755ac79820a : Rule (edge c88231e3916e0bffc) :=
  labelled_rule c88231e3916e0bffc c506505ea77394bb5 cfd54b652b3e91ad2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ce7d3a883e980310d) (by decide) (by decide)

def c2251123e982a8610 : Rule (edge caedfcd7d4a61e114) :=
  labelled_rule caedfcd7d4a61e114 cb217a9c8a334fc7e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c69141011e3412733) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c91ae63d0fc43d9b1 : Universal (edge c2566567e1fe2631d) 25 :=
  combine_pieces c2566567e1fe2631d cc704fa3caf3e1f15 cdac106a72b4a8fbf ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c95627e099e7fa4d5) (by exact @ccadd728ca4a1a513) (by decide) (by decide)

theorem cef64ba5da3d0705a : Universal (edge c08783f96cb2b947b) 22 :=
  combine_pieces c08783f96cb2b947b c4ac4039edefebcb2 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @cc965c9300f7543f4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cf4d06281a718a128 : Rule (edge c7c50a2baee33cb89) :=
  labelled_rule c7c50a2baee33cb89 c35fd240fe8596346 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c97a869a1654af8dd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6818ec0135df508f : Universal (edge ccd10b8e0e5131400) 20 :=
  by_window ([caec7ea8beb1152b2, c5c4a3d1aaf888658] : List (Rule (edge ccd10b8e0e5131400))).get 20 0 10 (by decide) (by decide)

def cf8319c00d99a59bb : Rule (edge cbb74eeeff018e29d) :=
  labelled_rule cbb74eeeff018e29d c506505ea77394bb5 cb97a5545b1656a90 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c724c2dd04ab71a5f) (by decide) (by decide)

theorem c730ac0cdfd0b79a8 : Universal (edge c53666c4ff700f820) 26 := by
  intro V _ R law room; exact single cba34b91a373633ec R law (by change 26≤_; omega)

noncomputable def c69e575af1ac00d58 : PortOrder.Rule (edge c7291df57051d23dc) :=
  PortOrder.labelled c7291df57051d23dc (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c96ff58407d940e54 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e c96ff58407d940e54 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @c95575be807e7e5af) (by exact @c7227043c9b76d235))
    c443887e1b7bac278 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7291df57051d23dc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e c96ff58407d940e54 c506505ea77394bb5) p)) (c443887e1b7bac278 e.1) (c443887e1b7bac278 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c67361cdcd5bddcaa : PortOrder.Rule (edge c296f40ff0688c874) :=
  PortOrder.labelled c296f40ff0688c874 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c96ff58407d940e54 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 c96ff58407d940e54 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @c95575be807e7e5af) (by exact @c7227043c9b76d235))
    c42b2d2c1a0679ff3 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c296f40ff0688c874.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 c96ff58407d940e54 c506505ea77394bb5) p)) (c42b2d2c1a0679ff3 e.1) (c42b2d2c1a0679ff3 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c0d3c120223b87e26 : PortOrder.Rule (edge c6875aafc32ba3b30) :=
  PortOrder.labelled c6875aafc32ba3b30 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c96ff58407d940e54 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 c96ff58407d940e54 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c95575be807e7e5af) (by exact @c7227043c9b76d235))
    c73856dbef4d78dd0 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c6875aafc32ba3b30.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 c96ff58407d940e54 c506505ea77394bb5) p)) (c73856dbef4d78dd0 e.1) (c73856dbef4d78dd0 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c54e0adc54a4ffe28 : Universal (edge cee20f59a1e8eef3c) 21 :=
  combine_pieces cee20f59a1e8eef3c c64046fe089281e2f cdec21c844b0a870c ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 11 (by exact @cfc77554a3be13271) (by exact @c1fc7839e952043b9) (by decide) (by decide)

def cd731b72283875fc2 : Rule (edge cfb6c7954d948bd3b) :=
  labelled_rule cfb6c7954d948bd3b c506505ea77394bb5 cda9c95d526025ef8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c68ebcbce91f027b4) (by decide) (by decide)

theorem c4886e18473e05a67 : Universal (edge c1cda2ab191cfedb3) 26 := by
  intro V _ R law room; exact single cdca882f067843981 R law (by change 26≤_; omega)

theorem ca5113524cf2009c6 : Universal (edge c890c4ff437c97b44) 14 :=
  combine_pieces c890c4ff437c97b44 c5ebfcd6d45ec0bfb c3f6352820471d48b ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 5 (by exact @c72ea01229ed7a67b) (by exact @cd861718e78dd3fa6) (by decide) (by decide)

def cfe0dce866bd74180 : Rule (edge cdf7903c96a3377e2) :=
  labelled_rule cdf7903c96a3377e2 c506505ea77394bb5 ccdf888821c5640c1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @ce6e25345fc57f36e) (by decide) (by decide)

def ca5ab3c1a69182729 : Rule (edge cc7a04426b8712f82) :=
  labelled_rule cc7a04426b8712f82 c506505ea77394bb5 c28cd19fc12ac6a64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ce45b595c54001d3b) (by decide) (by decide)

theorem cf94931ca644602b7 : Universal (edge ca9b0e9aa35844631) 16 :=
  combine_pieces ca9b0e9aa35844631 c5bf094dd8bfd1530 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    16 4 (by exact @c9131596c27b45b0a) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c99de711245bafdf4 : Rule (edge c232a8b8f6a356113) :=
  labelled_rule c232a8b8f6a356113 c506505ea77394bb5 c9c4fa096115939a3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c26bbe67ef4598a5d) (by decide) (by decide)

def c1782f9523788d002 : Rule (edge c232a8b8f6a356113) :=
  labelled_rule c232a8b8f6a356113 c23c160a343dda29e c5187f5b9d7047be1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c40863771c1a5c307) (by decide) (by decide)

def c38c53c7786b8a050 : Rule (edge ce7f72c91f4b7823a) :=
  labelled_rule ce7f72c91f4b7823a c506505ea77394bb5 c841733e9a6be86e3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cb60e98719be5bb58) (by decide) (by decide)

def c933cead4973cc732 : Rule (edge ce7f72c91f4b7823a) :=
  labelled_rule ce7f72c91f4b7823a c610b7f39ce6e06a1 c5187f5b9d7047be1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c40863771c1a5c307) (by decide) (by decide)

theorem c2a5a2be9693f2724 : Universal (edge c112390b0affdaf12) 20 :=
  combine_pieces c112390b0affdaf12 c64046fe089281e2f ce8b8f243e7738b8b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 10 (by exact @cfc77554a3be13271) (by exact @c12c7081d01176b5b) (by decide) (by decide)

theorem cd4de61ad7945c0c0 : Universal (edge c0600a6ec7d318cae) 25 :=
  combine_pieces c0600a6ec7d318cae c7124ec7953ca1e8d cc75d4a35d0cdd7f6 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 5, .inr 6, .inr 7, .inr 8]).get
    17 15 (by exact @cebb1da8e820cb6ab) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

def cec6af19f8cf7517e : Rule (edge c74c62e82eba5cd8f) :=
  labelled_rule c74c62e82eba5cd8f c8fc51f7eb37c7936 c5187f5b9d7047be1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c40863771c1a5c307) (by decide) (by decide)

theorem c80bff5dc71fadc04 : Universal (edge cba742676344200a6) 16 :=
  combine_pieces cba742676344200a6 c2b44bf1151dd8f79 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    16 4 (by exact @c58831c029376f13d) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c770c0c6ef3ddad9b : Rule (edge cb49cd43966169922) :=
  labelled_rule cb49cd43966169922 c506505ea77394bb5 cc31215622ab5ca2b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c231e610b55d32a46) (by decide) (by decide)

theorem c681da6652cf0683b : Universal (edge cb9c424d0ff4ef61c) 20 :=
  combine_pieces cb9c424d0ff4ef61c c5187f5b9d7047be1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c40863771c1a5c307) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c4662b83ab4fb7d32 : Rule (edge c47f1965202715c84) :=
  labelled_rule c47f1965202715c84 c506505ea77394bb5 ccc29d0ce2539a4cd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c04079108211a5810) (by decide) (by decide)

def c02f40ceff2460ba1 : Rule (edge c298dd55036145811) :=
  labelled_rule c298dd55036145811 c506505ea77394bb5 cceffa7222a10188b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cb1587edd51fc53dd) (by decide) (by decide)

theorem ca4b771f80be61c44 : Universal (edge c84255c13a820673f) 20 :=
  combine_pieces c84255c13a820673f c5187f5b9d7047be1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c40863771c1a5c307) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cabd8f4c4c425e9e3 : Universal (edge c91a430c52e9e6d9e) 16 :=
  combine_pieces c91a430c52e9e6d9e c0f1d05eb4b4b5244 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @ce946d2d3f83175b7) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c949566ff4d474349 : Universal (edge cf1315599159a663c) 17 :=
  combine_pieces cf1315599159a663c cc8529362840c2b67 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c3f72dc61078650b2) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c45bec61bbd09277b : Universal (edge c4309eb68c944f112) 16 :=
  by_window ([cd7a2e0d00587ffaf, c37b55352f479ffdf] : List (Rule (edge c4309eb68c944f112))).get 16 0 8 (by decide) (by decide)

theorem c11f253d4b8aeca43 : Universal (edge c1fe5f99d3f86308a) 19 :=
  combine_pieces c1fe5f99d3f86308a cc8792e6c04424349 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @c85e235dedf2e152c) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c9fac96de63ca1134 : Rule (edge cf684ff7998428323) :=
  labelled_rule cf684ff7998428323 ce9a9fe1773e586bb c39efeaa98b4e0e9f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 16 (by exact @ce3ccd51c0f0b29af) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

theorem cf4ba14b94e08ce0c : Universal (edge c764b268c9d362daf) 20 :=
  combine_pieces c764b268c9d362daf c0b59bc8fe857233a c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @c2eac77efd65f8560) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c101b209178ac6eb8 : Rule (edge ccdc90ee4077a9a8a) :=
  labelled_rule ccdc90ee4077a9a8a c21d6b4b6e2e72874 c39efeaa98b4e0e9f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 16 (by exact @c96a43e456a0e89a4) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

theorem c155571581211eae5 : Universal (edge c3bbe334a45ec4ee9) 20 :=
  combine_pieces c3bbe334a45ec4ee9 c0b59bc8fe857233a c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @c2eac77efd65f8560) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cd58f77d7f935c0e3 : Rule (edge ca7db14d14aac62fe) :=
  labelled_rule ca7db14d14aac62fe c66fe8c4eedcf99b7 c39efeaa98b4e0e9f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 16 (by exact @c05e2d8f6662d9e7a) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

theorem cf1a4527deb19726d : Universal (edge ccff2b215ca264b19) 20 :=
  combine_pieces ccff2b215ca264b19 c0b59bc8fe857233a c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @c2eac77efd65f8560) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def ce6c1786af28f9cf6 : Rule (edge c429c4a600b8b6b74) :=
  labelled_rule c429c4a600b8b6b74 c7fad7dbefe3c57fe c39efeaa98b4e0e9f ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 16 (by exact @c4e779bf0a02d3a83) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def c6f9801297885d899 : Rule (edge cdd068db4a9e52c49) :=
  labelled_rule cdd068db4a9e52c49 c318e866e782d32cc c639f8a1674aea34c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    2 10 (by exact @cdc2b1b079392c4a9) (by exact @c8a010306932f492a) (by decide) (by decide)

def c607bd3eb0a89e8d6 : Rule (edge ca06b6e6126e7fed3) :=
  labelled_rule ca06b6e6126e7fed3 c318e866e782d32cc c0719fe0f760358d2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    2 8 (by exact @cdc2b1b079392c4a9) (by exact @c995d6a086817811c) (by decide) (by decide)

theorem c3b0ea7c434e4429e : Universal (edge c74198370ca6f1952) 8 :=
  by_window ([ceeb8b06f15a4af30, c1595d3eaf902e671, ca3e69941479606dc, c1b6d3c11dc95a0ab] : List (Rule (edge c74198370ca6f1952))).get 8 0 4 (by decide) (by decide)

def c70276432ba9a7206 : Rule (edge cd2e8a4437a3ac5c9) :=
  labelled_rule cd2e8a4437a3ac5c9 c3f6352820471d48b ce2f766f3965de638 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    5 16 (by exact @cd861718e78dd3fa6) (by exact @cdbaa944ea29fe234) (by decide) (by decide)

theorem c693499efd46f5699 : Universal (edge caf1eff80f7cefc7c) 17 :=
  by_window ([cf66fb986d11d6b00, cd19783ffdcc4f6d5, c4eb6f7a15a790175] : List (Rule (edge caf1eff80f7cefc7c))).get 17 2 7 (by decide) (by decide)

def c0f078914f225fa8b : Rule (edge c3ced39baa63b33c1) :=
  labelled_rule c3ced39baa63b33c1 c7f26bb9220e70106 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 16 (by exact @ccc703347109a2ab0) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def c5cbff578ba8c891e : Rule (edge cc0ca286785bd6243) :=
  labelled_rule cc0ca286785bd6243 c7517c4eb6b9365ab c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 16 (by exact @c33502228f278a7e3) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def ce7b6f82acd5edc2f : Rule (edge c21f1cd413ef535d7) :=
  labelled_rule c21f1cd413ef535d7 c69d8d0d152c89ee5 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 16 (by exact @cc9f72d394a53c4be) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

theorem cbc4cbf9a8b8d6000 : Universal (edge cccc922cd791d05e5) 20 :=
  combine_pieces cccc922cd791d05e5 cc75d4a35d0cdd7f6 c38e4f5e8293cd484 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c2a80cc858f0d06cc) (by exact @c6c64f96cbb0a172e) (by decide) (by decide)

def c8f1fde0e75394d7c : Rule (edge cb462044715601cb5) :=
  labelled_rule cb462044715601cb5 c014a5221047c15a2 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 16 (by exact @cc8b27ec988f3f5f0) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def ce9bb2b34fba676c4 : Rule (edge c5faee841ae8c69ce) :=
  labelled_rule c5faee841ae8c69ce c333a878e83ea8d96 c7e14f38b784e7b18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6)]).get
    3 7 (by exact @c23283b870e88006f) (by exact @c424680a59ddc3997) (by decide) (by decide)

def cdd5f8730dff83ae0 : Rule (edge c220e8ad0bc780338) :=
  labelled_rule c220e8ad0bc780338 c318e866e782d32cc c7e14f38b784e7b18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 6)]).get
    2 7 (by exact @cdc2b1b079392c4a9) (by exact @c424680a59ddc3997) (by decide) (by decide)

def c26f99530b0db0e2a : Rule (edge ce292d54dc114991a) :=
  labelled_rule ce292d54dc114991a c4781a4657d72e7b6 c7e14f38b784e7b18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inr (.inl 6)]).get
    1 7 (by exact @cd06fbaed28e3fe49) (by exact @c424680a59ddc3997) (by decide) (by decide)

def cc8e80cfc3133336b : Rule (edge ca5c5827e62772986) :=
  labelled_rule ca5c5827e62772986 cab09b8411fb99fe2 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    7 16 (by exact @c30a81c0e10b8ef08) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def c5d3f8647b5f7be5b : Rule (edge c5257700d7a24c0cf) :=
  labelled_rule c5257700d7a24c0cf ca282e1e1c9e3dbd2 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 16 (by exact @cc5ecbedd8b054a9b) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def ce6ac00a1b90b8ff4 : Rule (edge c51bb47bc1adbca12) :=
  labelled_rule c51bb47bc1adbca12 c7ee418bb889beef0 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 16 (by exact @cb03968306f208b9c) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

def cca038ec1027e4570 : Rule (edge c13fab07eddbb4b04) :=
  labelled_rule c13fab07eddbb4b04 c52f71ffa3a6dcd08 c39efeaa98b4e0e9f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    9 16 (by exact @cbfca1ddaeeb0cd98) (by exact @c85c747cb9cbae0bb) (by decide) (by decide)

theorem c9295a13ba6b3be0d : Universal (edge ca9d6eb8371e0a5c8) 12 :=
  combine_pieces ca9d6eb8371e0a5c8 c8c55c3c6667d93e5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c052173ae816c188a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c219674876d4fde03 : Rule (edge c7a2268ec41c323fc) :=
  labelled_rule c7a2268ec41c323fc c506505ea77394bb5 c7e14f38b784e7b18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    0 7 (by exact @c7227043c9b76d235) (by exact @c424680a59ddc3997) (by decide) (by decide)

theorem c63527f4691748ba1 : Universal (edge c8f5896a3536106b3) 16 :=
  combine_pieces c8f5896a3536106b3 c0f1d05eb4b4b5244 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @ce946d2d3f83175b7) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c9f31efab7daef301 : Universal (edge c43d9646af2395ac6) 17 :=
  combine_pieces c43d9646af2395ac6 cc8529362840c2b67 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c3f72dc61078650b2) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem cff5ac8b323b6339a : Universal (edge cbf835469c4516c25) 19 :=
  combine_pieces cbf835469c4516c25 cc8792e6c04424349 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @c85e235dedf2e152c) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cb0dead3968aef382 : Rule (edge c8bc28a59c10f05e8) :=
  labelled_rule c8bc28a59c10f05e8 c7560227a30d21265 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cdde40388d490a609) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cee115690383a8ec5 : Universal (edge c91302c306f2abd8e) 14 :=
  by_window ([c50f5c4ed17bb6d9e, ca6a16fe204f09b43, c955d025ccda11e35] : List (Rule (edge c91302c306f2abd8e))).get 14 5 0 (by decide) (by decide)

def cc8130037cff043e2 : Rule (edge cb2c7f8e61b663342) :=
  labelled_rule cb2c7f8e61b663342 c318e866e782d32cc c48ccc793befd152b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cdd2abb4fab72b755) (by decide) (by decide)

theorem cf2209d5905c68dc9 : Universal (edge ccd5a1ccca65f2d36) 20 :=
  combine_pieces ccd5a1ccca65f2d36 cc75d4a35d0cdd7f6 c50535efe53320206 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 11 (by exact @c2a80cc858f0d06cc) (by exact @c189a949350befae5) (by decide) (by decide)

theorem ce0b8d5c316fb0c19 : Universal (edge cda055a3121f83b94) 15 :=
  combine_pieces cda055a3121f83b94 cc75d4a35d0cdd7f6 cf6e31052a120d75e ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 2 (by exact @c2a80cc858f0d06cc) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def ca31ec90fdb445bab : Rule (edge c5c8f95997cc36621) :=
  labelled_rule c5c8f95997cc36621 c4038fb9b25c265fd c7e14f38b784e7b18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3]).get
    4 7 (by exact @cc08c759421f57f75) (by exact @c424680a59ddc3997) (by decide) (by decide)

def c077aff89bac7b986 : Rule (edge cc9815b31d8ea0411) :=
  labelled_rule cc9815b31d8ea0411 c23c160a343dda29e c7e14f38b784e7b18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inl 3, .inl 4]).get
    5 7 (by exact @c3eac7d81e22cfc6b) (by exact @c424680a59ddc3997) (by decide) (by decide)

def c26b3931d9630aacf : Rule (edge caaefdb9ed5563c3a) :=
  labelled_rule caaefdb9ed5563c3a c4781a4657d72e7b6 c9357683487b3ef4a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inr (.inl 6), .inr (.inl 7)]).get
    1 8 (by exact @cd06fbaed28e3fe49) (by exact @c0d823c3cbc4df2a9) (by decide) (by decide)

theorem c35856dd17c02c4ee : Universal (edge cce9fc33ae08b6d89) 12 :=
  by_window ([cc0486d7aa65af8c8, cea3b8a0b409b6d4b] : List (Rule (edge cce9fc33ae08b6d89))).get 12 0 6 (by decide) (by decide)

theorem c6162d9358d720fad : Universal (edge c4b1a83c9ced6783c) 22 :=
  combine_pieces c4b1a83c9ced6783c c887a61ff125d5d62 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c970a5ae0c2127b13) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cd2e553bc9187943f : Rule (edge cf2756059c80710c7) :=
  labelled_rule cf2756059c80710c7 c2173d6f991883e70 cbb13e71984c7669d ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

theorem c0301270fd6df445b : Universal (edge c772aaacbc81d4a24) 22 :=
  combine_pieces c772aaacbc81d4a24 c887a61ff125d5d62 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c970a5ae0c2127b13) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def cebf32b867562965d : Rule (edge c0829eaa691e841b8) :=
  labelled_rule c0829eaa691e841b8 c3e2bf66ed6b41059 cbb13e71984c7669d ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

theorem c45354c6239431db5 : Universal (edge c5b5a8ab4d95d9a7e) 16 :=
  combine_pieces c5b5a8ab4d95d9a7e ce2f766f3965de638 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @cdbaa944ea29fe234) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cda33626ede682eaa : Universal (edge ce54a921344f0956e) 18 :=
  combine_pieces ce54a921344f0956e cde7ac3fa551b0aba cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @c27cc439f754a2887) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cfeb20d47ade9dc2c : Universal (edge cd5cdddcb3881b3d1) 20 :=
  combine_pieces cd5cdddcb3881b3d1 c19ec61e856fa8bab cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @c9661ee1014d19802) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem ccb48dff5183614d4 : Universal (edge c6d03c6083c6bb9b3) 21 :=
  combine_pieces c6d03c6083c6bb9b3 ceac1c9e58f0c4147 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c6a7b318ed5f2bd90) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def cd5a7e29df748ea75 : Rule (edge c47d7fbb75a0e591c) :=
  labelled_rule c47d7fbb75a0e591c c69d8d0d152c89ee5 cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 20 (by exact @cc9f72d394a53c4be) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

theorem c88b5ad5e0bee9c23 : Universal (edge caa5c116cf1471929) 21 :=
  combine_pieces caa5c116cf1471929 cc75d4a35d0cdd7f6 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @c2a80cc858f0d06cc) (by exact @c2285942f081c846a) (by decide) (by decide)

def c07af64d27d970311 : Rule (edge cbab7a63602038363) :=
  labelled_rule cbab7a63602038363 c506505ea77394bb5 c0dc47b0a51091b74 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c0710bf02930b38fc) (by decide) (by decide)

def cf4254eae07e28c9f : Rule (edge ce28eed2a9cb5abec) :=
  labelled_rule ce28eed2a9cb5abec c014a5221047c15a2 cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 20 (by exact @cc8b27ec988f3f5f0) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

def cbb225996831a0bdd : Rule (edge cef8109d42738e4fa) :=
  labelled_rule cef8109d42738e4fa c1788cdbadf40020c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @ce6564f175b69b3c8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd5d8fc92a65d0b4b : Universal (edge cba30828a2a1cddbd) 18 :=
  combine_pieces cba30828a2a1cddbd c317ad1db70535181 cb818350f12872577 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 4 (by exact @c980f4f10a108b4b6) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

def cd3ce61979d7176ca : Rule (edge cef8109d42738e4fa) :=
  labelled_rule cef8109d42738e4fa c0ac2352b3caf5ecb c887a61ff125d5d62 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @c970a5ae0c2127b13) (by decide) (by decide)

def caedfe2cce74c535d : Rule (edge cef8109d42738e4fa) :=
  labelled_rule cef8109d42738e4fa cc41115d31640a09c cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c531d89ddfd732936) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

def c2f1a005137b1c842 : Rule (edge cf23fa378f645d081) :=
  labelled_rule cf23fa378f645d081 c45ed36c5632d92ae cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @c19b8117560ea3f80) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

noncomputable def c098e49f4e84f8a76 : PortOrder.Rule (edge cf23fa378f645d081) :=
  PortOrder.labelled cf23fa378f645d081 (PortOrder.four 0 4 16 0) (PortOrder.four 0 6 19 0) (PortOrder.four 0 22 19 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c5b187d3a2fb1b44e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c5b187d3a2fb1b44e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c8cd866c4a436a1b4) (by exact @c7227043c9b76d235))
    c642cef5393e1fd0c (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf23fa378f645d081.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c5b187d3a2fb1b44e c506505ea77394bb5) p)) (c642cef5393e1fd0c e.1) (c642cef5393e1fd0c e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd0241721d8c9eccc : Universal (edge cb1257d9db8cba6c6) 17 :=
  combine_pieces cb1257d9db8cba6c6 cc70ac2acc2ec1144 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @ce53cf3579320f44b) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem ca185a127dece8a6d : Universal (edge c2d48f1dd849f2c61) 19 :=
  combine_pieces c2d48f1dd849f2c61 c8aa7bb7a7e88e0b6 cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @c2a1b3b28a48633fb) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem c5e201cf1e0fe23d0 : Universal (edge c5db323279c0ce1f7) 20 :=
  combine_pieces c5db323279c0ce1f7 c32d1a67cdb1dc0de cb818350f12872577 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c2eebd6723f244746) (by exact @cd8753a6bb94e4d3c) (by decide) (by decide)

theorem cad354c9d8c78eff3 : Universal (edge cf959a6dd2141cfcc) 21 :=
  combine_pieces cf959a6dd2141cfcc cc30a472019852026 cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @cd72cbd08216746e5) (by exact @c2285942f081c846a) (by decide) (by decide)

def c7a761105a0e07ef8 : Rule (edge cfc51e6dbb96ac35c) :=
  labelled_rule cfc51e6dbb96ac35c c506505ea77394bb5 ce9d2eb2def23d9da ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c2736b6cd93a797b1) (by decide) (by decide)

def cc15a9e6faaceebfe : Rule (edge c8152fc31e54a6fcc) :=
  labelled_rule c8152fc31e54a6fcc c7f27ef9b1f26ba5f cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @c5386fa7250073d7f) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

def cf54f83aa7fdc60d7 : Rule (edge c01c3a1b0a1d2bc1f) :=
  labelled_rule c01c3a1b0a1d2bc1f cadf229434975181c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c506cfe4e82cdd380) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c2d9e84b306d3b252 : Rule (edge c01c3a1b0a1d2bc1f) :=
  labelled_rule c01c3a1b0a1d2bc1f c950e2680d78b690a cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 20 (by exact @c36c912e33654c194) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

theorem c70e32203729438c5 : Universal (edge c00a2653db0e0c35a) 22 :=
  combine_pieces c00a2653db0e0c35a c887a61ff125d5d62 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c970a5ae0c2127b13) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c97dbccaf6a9a66b7 : Universal (edge c8e57e401bad156fd) 19 :=
  by_window ([cebece13804a9eecf, cfdab8ac08843ec82, cc36ed29addc4a144] : List (Rule (edge c8e57e401bad156fd))).get 19 0 8 (by decide) (by decide)

def ce88635dd08b9c6e9 : Rule (edge c68c1fa8ef110527b) :=
  labelled_rule c68c1fa8ef110527b c51988f9c03dcd3d1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c12f9793a97b67a43) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6a9cbf010e0d9e2e : Universal (edge ce444709b7c3e3314) 20 :=
  by_window ([c1acf805cd877da29, ca96c75bed172df68] : List (Rule (edge ce444709b7c3e3314))).get 20 0 10 (by decide) (by decide)

theorem c8b0ab1ee2008921f : Universal (edge c57fd6dc087e5c9ce) 21 :=
  combine_pieces c57fd6dc087e5c9ce cdac106a72b4a8fbf cb6d96e8530b894e1 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @ccadd728ca4a1a513) (by exact @c2285942f081c846a) (by decide) (by decide)

def cc6c8b07011eaf722 : Rule (edge c4a5bd0a4b2d81358) :=
  labelled_rule c4a5bd0a4b2d81358 c506505ea77394bb5 cd570d73b7fbf79c2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c8733d4bd7e59fd69) (by decide) (by decide)

def c8fdd57eb7a5a72d2 : Rule (edge c4539a163751a2e67) :=
  labelled_rule c4539a163751a2e67 c0b149af1820c471a cbb13e71984c7669d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 20 (by exact @cf7b5129eaf284fbc) (by exact @ca0da91562bdc6c7a) (by decide) (by decide)

def c295f548e9da1dbcb : Rule (edge c1aaa574b100dfde7) :=
  labelled_rule c1aaa574b100dfde7 c506505ea77394bb5 c5d81ba48bbcd0f3a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ca4ef9a834b745b63) (by decide) (by decide)

theorem ce7def6da52771ab3 : Universal (edge c1f0e6af6dbd0dd4a) 21 :=
  combine_pieces c1f0e6af6dbd0dd4a ca49ed4195f423b48 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    21 7 (by exact @c986b1c23077574b2) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c1767ccaeb2de3bb8 : Rule (edge c39027cf16df119e4) :=
  labelled_rule c39027cf16df119e4 c7fad7dbefe3c57fe cb37b3b37ec8271bf ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @c4e779bf0a02d3a83) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem ca7abb18044b497ad : Universal (edge ccc78b54251b70233) 21 :=
  combine_pieces ccc78b54251b70233 ca49ed4195f423b48 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    21 8 (by exact @c986b1c23077574b2) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cb4ab002ea16f4d2c : Rule (edge c09b78061c4cef287) :=
  labelled_rule c09b78061c4cef287 c2173d6f991883e70 cb37b3b37ec8271bf ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c7296313d02fa6288) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem cd452a1d8fcd534f3 : Universal (edge cac5ecb5243dbff8e) 16 :=
  combine_pieces cac5ecb5243dbff8e ce2f766f3965de638 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 4 (by exact @cdbaa944ea29fe234) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c880e84ae76951521 : Rule (edge c7020a41d88e61879) :=
  labelled_rule c7020a41d88e61879 c6b2622e6fa0cb775 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cbdd5d3e2bcaa0e98) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf3d377502e94f1ec : Universal (edge c57315306d3e8ee5f) 18 :=
  combine_pieces c57315306d3e8ee5f cde7ac3fa551b0aba c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 4 (by exact @c27cc439f754a2887) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem ccf9dab16083191e4 : Universal (edge cbb7dde75cbecc67b) 20 :=
  combine_pieces cbb7dde75cbecc67b c19ec61e856fa8bab c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @c9661ee1014d19802) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def cf96f3ce0ba5b67a3 : Rule (edge c178e71ce8e22c7c4) :=
  labelled_rule c178e71ce8e22c7c4 c7517c4eb6b9365ab cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 19 (by exact @c33502228f278a7e3) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem c7b47fd1c8c555be9 : Universal (edge c4f25b45af7f2e324) 21 :=
  combine_pieces c4f25b45af7f2e324 ceac1c9e58f0c4147 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c6a7b318ed5f2bd90) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c81027d89af7b3297 : Rule (edge c73b27422acd842cb) :=
  labelled_rule c73b27422acd842cb c69d8d0d152c89ee5 cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 19 (by exact @cc9f72d394a53c4be) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem c408b62ed8b1894e3 : Universal (edge ccca139bfec827a0c) 21 :=
  combine_pieces ccca139bfec827a0c cc75d4a35d0cdd7f6 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @c2a80cc858f0d06cc) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

def c63e1020106438bf8 : Rule (edge c5e174cefc3211edc) :=
  labelled_rule c5e174cefc3211edc c506505ea77394bb5 cc42d32f70003edb3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cfaf1d16c5a607007) (by decide) (by decide)

def cc446ead6b7dbfcca : Rule (edge ce7ec99ac8c66809b) :=
  labelled_rule ce7ec99ac8c66809b c014a5221047c15a2 cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 19 (by exact @cc8b27ec988f3f5f0) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

def c6e4340e7bab5f298 : Rule (edge c482a70ba389e1cb6) :=
  labelled_rule c482a70ba389e1cb6 cc41115d31640a09c cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 19 (by exact @c531d89ddfd732936) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

noncomputable def c232a32db9d40c3f2 : PortOrder.Rule (edge c482a70ba389e1cb6) :=
  PortOrder.labelled c482a70ba389e1cb6 (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 21 17 0)
    (PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c62467d18ede29b65 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca7041f2c8a3cbc40 c62467d18ede29b65 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c7ef576e8d13563da) (by exact @c2e4f5c8549ed7bf9) (by exact @c7227043c9b76d235))
    ce9c57d7122fe83d1 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c482a70ba389e1cb6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca7041f2c8a3cbc40 c62467d18ede29b65 c506505ea77394bb5) p)) (ce9c57d7122fe83d1 e.1) (ce9c57d7122fe83d1 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c00e020ac88516f8e : Universal (edge ce09e0b022718ba61) 17 :=
  combine_pieces ce09e0b022718ba61 cc70ac2acc2ec1144 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @ce53cf3579320f44b) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c214db545e26ea6a2 : Universal (edge c8da34c7d60780acd) 19 :=
  combine_pieces c8da34c7d60780acd c8aa7bb7a7e88e0b6 c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @c2a1b3b28a48633fb) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

theorem c374b874fa14b1e67 : Universal (edge c4c5880814de7ca63) 20 :=
  combine_pieces c4c5880814de7ca63 c32d1a67cdb1dc0de c147beb9bb9d8fad7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @c2eebd6723f244746) (by exact @c2e762c9b13208d3d) (by decide) (by decide)

def c81d61900a292242f : Rule (edge cddd47468db4c3b6b) :=
  labelled_rule cddd47468db4c3b6b c7ee418bb889beef0 cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @cb03968306f208b9c) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem cab3d737efce39b95 : Universal (edge c00f0c65070fd4f00) 21 :=
  combine_pieces c00f0c65070fd4f00 cc30a472019852026 ca5c1b310ba015983 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 12 (by exact @cd72cbd08216746e5) (by exact @c7e6c268fae77ba07) (by decide) (by decide)

def c09eb0fe4f449a30f : Rule (edge c667368ed80aa54a2) :=
  labelled_rule c667368ed80aa54a2 c506505ea77394bb5 cd03e1e082b9d60de ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @ced37419bdccd629f) (by decide) (by decide)

def c3acd67280a05d58b : Rule (edge ca71549c8bfb1427e) :=
  labelled_rule ca71549c8bfb1427e c7f27ef9b1f26ba5f cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    13 19 (by exact @c5386fa7250073d7f) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

def c66b0d00d57cf68d8 : Rule (edge ca348063fec876f2f) :=
  labelled_rule ca348063fec876f2f cd7e1f0f6a8ccee93 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c99d3ba17df981dd7) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c33aa3574c96ed4f6 : Rule (edge ca348063fec876f2f) :=
  labelled_rule ca348063fec876f2f c2be4a491bcf37cda cb37b3b37ec8271bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    11 19 (by exact @c3c9adf61a4170915) (by exact @cb321ffe18df2d9a8) (by decide) (by decide)

theorem c37f03797fb681c01 : Universal (edge c801f4afe09c78355) 15 :=
  combine_pieces c801f4afe09c78355 c037fbe53c22ea4e0 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 6 (by exact @c106fb8b3f2944289) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c6748fb1ef6ddf035 : Universal (edge c23a5a2666c3f5d16) 16 :=
  combine_pieces c23a5a2666c3f5d16 c5899820cb5795b50 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 6 (by exact @c9079bf4e402fbff7) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c51fc3d8f9bd999ec : Universal (edge c1d477f50f1be9a26) 17 :=
  combine_pieces c1d477f50f1be9a26 c7d5e995fb98292e8 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c15d5f7294192decc) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem c6aeb136f6da48d18 : Universal (edge cfc0747570334672e) 19 :=
  combine_pieces cfc0747570334672e c12c3c2f80be300e2 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @caff28fc9fcee79c8) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c119227f02d960249 : Rule (edge cac03cb074ef57c62) :=
  labelled_rule cac03cb074ef57c62 ce9a9fe1773e586bb cafe2efcef4547cd6 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4]).get
    8 16 (by exact @ce3ccd51c0f0b29af) (by exact @c4782502162e74c29) (by decide) (by decide)

theorem c374b5123ca4e6bd9 : Universal (edge cc2c1611fea61bc66) 20 :=
  combine_pieces cc2c1611fea61bc66 c7774c108142d08fe c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @c931c77baddb88eb7) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cbc5f9adfd5cc8b1d : Rule (edge cbf86097364660359) :=
  labelled_rule cbf86097364660359 c21d6b4b6e2e72874 cafe2efcef4547cd6 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    10 16 (by exact @c96a43e456a0e89a4) (by exact @c4782502162e74c29) (by decide) (by decide)

theorem c02dcbb772f3c7217 : Universal (edge c9f07b217bc2fa806) 20 :=
  combine_pieces c9f07b217bc2fa806 c7774c108142d08fe c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @c931c77baddb88eb7) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c91bc970e8d8cef21 : Rule (edge c9e3a3ed4fc9a848a) :=
  labelled_rule c9e3a3ed4fc9a848a c66fe8c4eedcf99b7 cafe2efcef4547cd6 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    12 16 (by exact @c05e2d8f6662d9e7a) (by exact @c4782502162e74c29) (by decide) (by decide)

theorem c5eb553a3ec5c8cd7 : Universal (edge cf9be45cac70285db) 20 :=
  combine_pieces cf9be45cac70285db c7774c108142d08fe c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @c931c77baddb88eb7) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def c05920bdd4095befb : Rule (edge c1da13ad7749ce3a3) :=
  labelled_rule c1da13ad7749ce3a3 c7fad7dbefe3c57fe cafe2efcef4547cd6 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    14 16 (by exact @c4e779bf0a02d3a83) (by exact @c4782502162e74c29) (by decide) (by decide)

theorem cacfb3a56dfd71ec2 : Universal (edge c93d8759376442d3d) 17 :=
  combine_pieces c93d8759376442d3d cec7f2e58bbe3597c ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c4cf696abc5f0c8ec) (by exact @c7ef576e8d13563da) (by decide) (by decide)

theorem ccb27c29a7747f075 : Universal (edge c4c3a9e5f4de34ad1) 12 :=
  combine_pieces c4c3a9e5f4de34ad1 c80d99b7e96bb0a8d c50c47ec4eaf2916f ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    12 3 (by exact @ca82a7806c60d3e44) (by exact @c66696e2a5746efc7) (by decide) (by decide)

def c705b636c7b0f2486 : Rule (edge c463611812f963506) :=
  labelled_rule c463611812f963506 c383e005e8275dc53 ce2f766f3965de638 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cf0dde4db00570c81) (by exact @cdbaa944ea29fe234) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

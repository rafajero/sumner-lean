import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x07
import Sumner_SingleLayer04x08
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c637cefe73f610a17 : Universal (edge c8d0a01e8901744be) 28 :=
  by_window ([cd9130b684de436e7, ce46aeb279d922009] : List (Rule (edge c8d0a01e8901744be))).get 28 14 0 (by decide) (by decide)

def cb1fbcf1a9b667ece : Rule (edge cd7eb62a104976b7b) :=
  labelled_rule cd7eb62a104976b7b c1d88ac5683c4e104 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    20 0 (by exact @cfe09da9928388300) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2eb5a3605addb61a : Universal (edge cd7eb62a104976b7b) 30 :=
  PortOrder.by_crossing ([c7c9fbfbab9addbdc, cb1fbcf1a9b667ece] : List (Rule (edge cd7eb62a104976b7b))).get ([c222dbfd042282720] : List (PortOrder.Rule (edge cd7eb62a104976b7b))).get 30 15 (by decide) (by decide) (by decide)

theorem c095d59b5841e4d8b : Universal (edge ce493616a96b7eb99) 32 :=
  PortOrder.by_crossing ([cd8fc320fc7dae9ae, c11beb678489faf36] : List (Rule (edge ce493616a96b7eb99))).get ([ce4e3214f07f3927b] : List (PortOrder.Rule (edge ce493616a96b7eb99))).get 32 16 (by decide) (by decide) (by decide)

theorem c28b7c79c2cea3083 : Universal (edge cf784007cb66f44c3) 24 :=
  combine_pieces cf784007cb66f44c3 cdb6889cc19284093 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 3 (by exact @cf60a4a283d902f49) (by exact @c23283b870e88006f) (by decide) (by decide)

def cda56c34679922227 : Rule (edge caa5fd2dedb2c44a1) :=
  labelled_rule caa5fd2dedb2c44a1 cf784007cb66f44c3 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    24 0 (by exact @c28b7c79c2cea3083) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c443b18e3879ce244 : Universal (edge caa5fd2dedb2c44a1) 34 :=
  PortOrder.by_crossing ([c30cd2d62d82ace11, cda56c34679922227] : List (Rule (edge caa5fd2dedb2c44a1))).get ([c00249be061c5dd59] : List (PortOrder.Rule (edge caa5fd2dedb2c44a1))).get 34 17 (by decide) (by decide) (by decide)

theorem cb173381242778c64 : Universal (edge cede7986c36e66c88) 19 :=
  combine_pieces cede7986c36e66c88 cf29c9f504ccaac2f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 3 (by exact @c811934880ed09c18) (by exact @c23283b870e88006f) (by decide) (by decide)

def cb4831e9b3fe82413 : Rule (edge c8c52595e9c321288) :=
  labelled_rule c8c52595e9c321288 cede7986c36e66c88 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 0 (by exact @cb173381242778c64) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6bf88f27018b451d : Universal (edge c8c52595e9c321288) 26 :=
  ScoreSeed.by_scores ([c1efccaf6c6e87100, ccaee1baf2a9b05e3, cb4831e9b3fe82413] : List (Rule (edge c8c52595e9c321288))).get 26 11 13 (by decide) cf14e14710d7dea3d

theorem c22da31211cea1452 : Universal (edge c671e8ece4485548f) 26 :=
  combine_pieces c671e8ece4485548f c8c52595e9c321288 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 3 (by exact @c6bf88f27018b451d) (by exact @c23283b870e88006f) (by decide) (by decide)

def cb083aad36213ee0a : Rule (edge cbb639d10830e1f25) :=
  labelled_rule cbb639d10830e1f25 c671e8ece4485548f c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    26 0 (by exact @c22da31211cea1452) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c37334db9bba02625 : Universal (edge cbb639d10830e1f25) 36 :=
  PortOrder.by_crossing ([c2f7a481890237e1e, cb083aad36213ee0a] : List (Rule (edge cbb639d10830e1f25))).get ([c681f998117821d21] : List (PortOrder.Rule (edge cbb639d10830e1f25))).get 36 18 (by decide) (by decide) (by decide)

theorem cd5a1de5a8bbf1bab : Universal (edge c8933e1b8b27b047f) 21 :=
  combine_pieces c8933e1b8b27b047f ce8f428be4f3b7194 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 3 (by exact @c68d11df2b2d6357e) (by exact @c23283b870e88006f) (by decide) (by decide)

def c21f30a3aacd9c8f0 : Rule (edge c7935458bf4623cad) :=
  labelled_rule c7935458bf4623cad c8933e1b8b27b047f c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    21 0 (by exact @cd5a1de5a8bbf1bab) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb89f68c686f2b8e2 : Universal (edge c7935458bf4623cad) 28 :=
  ScoreSeed.by_scores ([c657f1d55a0a04c63, ceb55f1c4e7cef7b2, c21f30a3aacd9c8f0] : List (Rule (edge c7935458bf4623cad))).get 28 12 14 (by decide) c9e9b7d7cafc1c546

theorem ca23ab7b42030eb47 : Universal (edge cba98568ded4565e4) 28 :=
  combine_pieces cba98568ded4565e4 c7935458bf4623cad c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 3 (by exact @cb89f68c686f2b8e2) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce354fc996dcec6e2 : Rule (edge c01ec12643db05015) :=
  labelled_rule c01ec12643db05015 cba98568ded4565e4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    28 0 (by exact @ca23ab7b42030eb47) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c19f51999c62c96a3 : Universal (edge c01ec12643db05015) 38 :=
  PortOrder.by_crossing ([c119113d84a42ebca, ce354fc996dcec6e2] : List (Rule (edge c01ec12643db05015))).get ([cf1d1ccb8e3a0a221] : List (PortOrder.Rule (edge c01ec12643db05015))).get 38 19 (by decide) (by decide) (by decide)

theorem c9724358f99f33da7 : Universal (edge c349bb98a18dfda72) 40 := by
  intro V _ R ht room
  apply SingleCatalog.finite_family c349bb98a18dfda72 cdf7c7778bbeb0e2f {0, 1, 6} c77ea3d0d4a453718 true (by decide) (by decide) _ R ht room
  intro U _ S hs size
  exact PendantPivot.at_counts (a:=1) (t:=0) (extra:=1) (edge cdf7c7778bbeb0e2f) {0, 1, 6} (by exact @cf05476d98e49a6ad)
    (by decide) (by decide) (fun _ => by exact @cc17d5131d91dc4e6) (fun _ => by decide) S hs (by rw [Fintype.card_fin]; exact size)

theorem s53pruned (j e : ℕ) (small : 12+j<21) (enough : s53coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7238a65db8b6ec9a) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2ef93980238bbda2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c1d7a3cab64f1386d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c46777cd2db064270 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c7cb2c65696164a4e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8d0a01e8901744be (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c637cefe73f610a17) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd7eb62a104976b7b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c2eb5a3605addb61a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce493616a96b7eb99 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c095d59b5841e4d8b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caa5fd2dedb2c44a1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c443b18e3879ce244) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbb639d10830e1f25 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c37334db9bba02625) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c01ec12643db05015 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c19f51999c62c96a3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c349bb98a18dfda72 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c9724358f99f33da7) (by omega)

theorem s53tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s53coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c563b7ff8e4b5d719))) (p:=11) (edge c7238a65db8b6ec9a) {0} 3 ⟨s53labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c7238a65db8b6ec9a) {0} (by exact @cdeb4bd722d129dd6)
    (by omega) (by decide) (fun h => by exact @s53pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c1c67c7f973654782 : Rule (edge c563b7ff8e4b5d719) :=
  labelled_rule c563b7ff8e4b5d719 ccec882bf01087fd2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @c98005bb4e790cc99) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c67dae44a5e52a7d1 : Universal (edge c59dabd3c3b65073e) 19 :=
  combine_pieces c59dabd3c3b65073e c287ff8e3213c7e59 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 3 (by exact @c336e9ea171d2b351) (by exact @c23283b870e88006f) (by decide) (by decide)

def c67f5a42e92433496 : Rule (edge c563b7ff8e4b5d719) :=
  labelled_rule c563b7ff8e4b5d719 c506505ea77394bb5 c59dabd3c3b65073e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c67dae44a5e52a7d1) (by decide) (by decide)

theorem c0798de8f630a7978 : Universal (edge c563b7ff8e4b5d719) 29 :=
  ScoreSeed.by_scores ([ce7ce5c79a5c8dfee, c1c67c7f973654782, c67f5a42e92433496] : List (Rule (edge c563b7ff8e4b5d719))).get 29 11 15 (by decide) c953343341bf75290

theorem s53r0t0 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 0 0) 29 :=
  SingleCatalog.placed _ c563b7ff8e4b5d719 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0798de8f630a7978) (by decide)

def c0d97d8bb4673074a : Rule (edge c00feae606ebc4972) :=
  labelled_rule c00feae606ebc4972 cdcd61a0054a5299b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @cad60041707fb1479) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4480504cb5b4fa48 : Universal (edge c121f986cba327aa5) 22 :=
  combine_pieces c121f986cba327aa5 c72866877618bd2cf c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 3 (by exact @cde25a147d91fd5dc) (by exact @c23283b870e88006f) (by decide) (by decide)

def c8c417195d6fa744d : Rule (edge c00feae606ebc4972) :=
  labelled_rule c00feae606ebc4972 c506505ea77394bb5 c121f986cba327aa5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4480504cb5b4fa48) (by decide) (by decide)

theorem c1a5655554e3ddfc7 : Universal (edge c00feae606ebc4972) 31 :=
  ScoreSeed.by_scores ([c1529ea1cb086ebd7, c0d97d8bb4673074a, c8c417195d6fa744d] : List (Rule (edge c00feae606ebc4972))).get 31 11 17 (by decide) c69fa6154814be5ca

theorem s53r1t0 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 1 0) 31 :=
  SingleCatalog.placed _ c00feae606ebc4972 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c1a5655554e3ddfc7) (by decide)

theorem c09993fe74dce1499 : Universal (edge c668ab697ccdf0da6) 21 :=
  combine_pieces c668ab697ccdf0da6 c39f70b4a387715e8 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 6 (by exact @c039eb3890719b4da) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c7ca09285757631d1 : Rule (edge cb94930e815de2892) :=
  labelled_rule cb94930e815de2892 c668ab697ccdf0da6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c09993fe74dce1499) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0f61d173904e7f71 : Universal (edge c0b58e5c660970919) 23 :=
  ScoreSeed.by_scores ([ce84f0057e259dd49, c1a2dc36786b1762e, c2c4fe16814838d60, cf136e343e565c346] : List (Rule (edge c0b58e5c660970919))).get 23 11 13 (by decide) (PortOrder.turn_middle (D:=edge c0b58e5c660970919) (E:=edge c5459211c4ae6056a) (by decide) c01e7e0db52374b46 (by decide))

theorem c68f4d4a61b7eb7dd : Universal (edge c2e05be6589d2c098) 23 :=
  combine_pieces c2e05be6589d2c098 c0b58e5c660970919 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @c0f61d173904e7f71) (by exact @c23283b870e88006f) (by decide) (by decide)

def cae8a2ed98feeea2e : Rule (edge cb94930e815de2892) :=
  labelled_rule cb94930e815de2892 c506505ea77394bb5 c2e05be6589d2c098 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c68f4d4a61b7eb7dd) (by decide) (by decide)

theorem cfc3f69e2eda18564 : Universal (edge cb94930e815de2892) 33 :=
  ScoreSeed.by_scores ([c36a7c949942ed094, c7ca09285757631d1, cae8a2ed98feeea2e] : List (Rule (edge cb94930e815de2892))).get 33 12 18 (by decide) c7b71e5b1ea5cf2bd

theorem s53r2t0 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 2 0) 33 :=
  SingleCatalog.placed _ cb94930e815de2892 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cfc3f69e2eda18564) (by decide)

def c33fd95cd835b2c1f : Rule (edge ccfcda9d011190c14) :=
  labelled_rule ccfcda9d011190c14 c64e348ddacc17336 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c106548c5001a4844) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9ff17d2524cb78ff : Universal (edge c4f883e4b499e787f) 24 :=
  combine_pieces c4f883e4b499e787f c39ee5c172d730ca5 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 3 (by exact @c94731b67b22d33c4) (by exact @c23283b870e88006f) (by decide) (by decide)

def cf0d34f196fdc3528 : Rule (edge ccfcda9d011190c14) :=
  labelled_rule ccfcda9d011190c14 c506505ea77394bb5 c4f883e4b499e787f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c9ff17d2524cb78ff) (by decide) (by decide)

theorem c828274d20747d952 : Universal (edge ccfcda9d011190c14) 35 :=
  ScoreSeed.by_scores ([c2a97fe84ce71fb70, c33fd95cd835b2c1f, cf0d34f196fdc3528, c1736eb15ab21538d] : List (Rule (edge ccfcda9d011190c14))).get 35 14 19 (by decide) c92f926dcffca3bf6

theorem s53r3t0 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 3 0) 35 :=
  SingleCatalog.placed _ ccfcda9d011190c14 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c828274d20747d952) (by decide)

theorem ce044a87d2d60dd82 : Universal (edge c350f9f0b185be5a9) 23 :=
  by_window ([c3024c956d2d8ff44, c071afb9f1b144de6] : List (Rule (edge c350f9f0b185be5a9))).get 23 11 0 (by decide) (by decide)

theorem cbf83a0f3301bbe62 : Universal (edge c45662ebc3ec89374) 23 :=
  combine_pieces c45662ebc3ec89374 c350f9f0b185be5a9 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @ce044a87d2d60dd82) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c03efe0d31fc5eada : Rule (edge c5668255544da07e8) :=
  labelled_rule c5668255544da07e8 c45662ebc3ec89374 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @cbf83a0f3301bbe62) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0eb68e73b760e46c : Rule (edge c19d2a0a0871ed9d2) :=
  labelled_rule c19d2a0a0871ed9d2 c51bb4b50f34efe4f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c876b0fb696c09726) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4cd508f6f1b0946f : Universal (edge c19d2a0a0871ed9d2) 24 :=
  by_window ([c0eb68e73b760e46c, c1bc47ba3e16b6bd1] : List (Rule (edge c19d2a0a0871ed9d2))).get 24 12 0 (by decide) (by decide)

theorem c619d87ea7c444404 : Universal (edge cc2f9e435ea7e2023) 24 :=
  combine_pieces cc2f9e435ea7e2023 c19d2a0a0871ed9d2 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 3 (by exact @c4cd508f6f1b0946f) (by exact @c23283b870e88006f) (by decide) (by decide)

def c7df0ba123de9505b : Rule (edge c5668255544da07e8) :=
  labelled_rule c5668255544da07e8 c506505ea77394bb5 cc2f9e435ea7e2023 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c619d87ea7c444404) (by decide) (by decide)

theorem cda3c7aae95e40886 : Universal (edge c5668255544da07e8) 37 :=
  ScoreSeed.by_scores ([c2cf4f3c76319a8a6, c03efe0d31fc5eada, cd7187f7915675ecc, c7df0ba123de9505b] : List (Rule (edge c5668255544da07e8))).get 37 16 20 (by decide) c2aa74f962fdbe1fb

theorem s53r4t0 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 4 0) 37 :=
  SingleCatalog.placed _ c5668255544da07e8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cda3c7aae95e40886) (by decide)

def c3cf611c39d2033c0 : Rule (edge c7588e3b9a4163ac5) :=
  labelled_rule c7588e3b9a4163ac5 cd138f6fdfc335ba5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @ce89cac8549a3b981) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5b606a3efff61507 : Universal (edge c9185069e4bc33644) 20 :=
  combine_pieces c9185069e4bc33644 cf483a75a5d848bdf c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 3 (by exact @c3a1a8e03524be743) (by exact @c23283b870e88006f) (by decide) (by decide)

def c8d82b0d631c0890b : Rule (edge c7588e3b9a4163ac5) :=
  labelled_rule c7588e3b9a4163ac5 c506505ea77394bb5 c9185069e4bc33644 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5b606a3efff61507) (by decide) (by decide)

theorem c5998dda3970ea7ea : Universal (edge c7588e3b9a4163ac5) 31 :=
  PortOrder.by_crossing ([c3cf611c39d2033c0, cd5456bd12bd846b9, c8d82b0d631c0890b] : List (Rule (edge c7588e3b9a4163ac5))).get ([c1ce9c59117a557d0, cc625a78a715d174a] : List (PortOrder.Rule (edge c7588e3b9a4163ac5))).get 31 15 (by decide) (by decide) (by decide)

theorem s53r0t1 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 0 1) 31 :=
  SingleCatalog.placed _ c7588e3b9a4163ac5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5998dda3970ea7ea) (by decide)

theorem ca5b34e591c2b1c75 : Universal (edge c4f17e20ac2f097d4) 20 :=
  combine_pieces c4f17e20ac2f097d4 cdfb1e66d78be6697 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c885780312f8af7ac) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c87f40eddb7ebd222 : Rule (edge cc9118d5de831fa60) :=
  labelled_rule cc9118d5de831fa60 c4f17e20ac2f097d4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @ca5b34e591c2b1c75) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf65012322251e608 : Universal (edge ce0c4dc18d9eb906a) 22 :=
  combine_pieces ce0c4dc18d9eb906a cd613adc6254e9e3a c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @ccc84d9689a7de498) (by exact @c23283b870e88006f) (by decide) (by decide)

def c35c51dc4e55167e5 : Rule (edge cc9118d5de831fa60) :=
  labelled_rule cc9118d5de831fa60 c506505ea77394bb5 ce0c4dc18d9eb906a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf65012322251e608) (by decide) (by decide)

theorem c817a79d9b2da6356 : Universal (edge cc9118d5de831fa60) 33 :=
  ScoreSeed.by_scores ([c45eeab509001c32e, c87f40eddb7ebd222, c35c51dc4e55167e5] : List (Rule (edge cc9118d5de831fa60))).get 33 13 18 (by decide) c2816dc5e944e1b08

theorem s53r1t1 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 1 1) 33 :=
  SingleCatalog.placed _ cc9118d5de831fa60 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c817a79d9b2da6356) (by decide)

def c2e6708029b359c70 : Rule (edge c9ce51edbc04a662a) :=
  labelled_rule c9ce51edbc04a662a cef90499a8a306c55 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    22 0 (by exact @c901efddf69a9f0fe) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cea06a4339ca2e6c0 : Universal (edge c0e79961748cf4ffe) 23 :=
  combine_pieces c0e79961748cf4ffe c04eb610216c07ba6 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 3 (by exact @cca69bc618513e22a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4b6c1683e2fc1db1 : Rule (edge c9ce51edbc04a662a) :=
  labelled_rule c9ce51edbc04a662a c506505ea77394bb5 c0e79961748cf4ffe ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cea06a4339ca2e6c0) (by decide) (by decide)

theorem c0fc028c591ac3558 : Universal (edge c9ce51edbc04a662a) 35 :=
  ScoreSeed.by_scores ([c4f59ab9782ffc4f9, c2e6708029b359c70, c4b6c1683e2fc1db1, cd5521cb00eb58237] : List (Rule (edge c9ce51edbc04a662a))).get 35 14 19 (by decide) c9ebce2bd9a71794d

theorem s53r2t1 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 2 1) 35 :=
  SingleCatalog.placed _ c9ce51edbc04a662a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c0fc028c591ac3558) (by decide)

theorem c0e4525e321e16e49 : Universal (edge ccf8bac45710f7ac1) 22 :=
  by_window ([cc4110e8bcee71de4, c052dbdcc255efff9] : List (Rule (edge ccf8bac45710f7ac1))).get 22 11 0 (by decide) (by decide)

theorem c646d9ce689af8037 : Universal (edge cbb1b86e88b2cdd46) 22 :=
  combine_pieces cbb1b86e88b2cdd46 ccf8bac45710f7ac1 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c0e4525e321e16e49) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c258ab71687c1cadc : Rule (edge cbe2f84899dd416e9) :=
  labelled_rule cbe2f84899dd416e9 cbb1b86e88b2cdd46 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c646d9ce689af8037) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cd7a91d5ec0d14ff6 : Rule (edge c527992879917028c) :=
  labelled_rule c527992879917028c c57342a75260d32df c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @cfa0a043679a56396) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c36b0d944292bf640 : Universal (edge c527992879917028c) 24 :=
  by_window ([cd7a91d5ec0d14ff6, c077ed64a97fe0c25] : List (Rule (edge c527992879917028c))).get 24 12 0 (by decide) (by decide)

theorem c1d3220764ce2f213 : Universal (edge c666fb102ad132187) 24 :=
  combine_pieces c666fb102ad132187 c527992879917028c c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 3 (by exact @c36b0d944292bf640) (by exact @c23283b870e88006f) (by decide) (by decide)

def c090e7ef60893e13e : Rule (edge cbe2f84899dd416e9) :=
  labelled_rule cbe2f84899dd416e9 c506505ea77394bb5 c666fb102ad132187 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c1d3220764ce2f213) (by decide) (by decide)

theorem cb5ba8e9e6f4f0c6a : Universal (edge cbe2f84899dd416e9) 37 :=
  ScoreSeed.by_scores ([c8cc58de30c629429, c258ab71687c1cadc, c090e7ef60893e13e, cea0b78fd1bafe531] : List (Rule (edge cbe2f84899dd416e9))).get 37 16 20 (by decide) c1684971b1ad524d7

theorem s53r3t1 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 3 1) 37 :=
  SingleCatalog.placed _ cbe2f84899dd416e9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cb5ba8e9e6f4f0c6a) (by decide)

theorem c79cab053a3d33350 : Universal (edge c47f97be8ab51954c) 20 :=
  combine_pieces c47f97be8ab51954c c21ad9d069112392c c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c9757d75af34d578a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c5da8e8526ca4dac7 : Rule (edge cf1870bf8b4f025e5) :=
  labelled_rule cf1870bf8b4f025e5 c47f97be8ab51954c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c79cab053a3d33350) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1d6d93e7bbafcd06 : Universal (edge c3d2de6697a1a121b) 21 :=
  combine_pieces c3d2de6697a1a121b c407fb4ae0a333c69 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 3 (by exact @c46491dd1e21b69f4) (by exact @c23283b870e88006f) (by decide) (by decide)

def c9d72c3e2a6bfb794 : Rule (edge cf1870bf8b4f025e5) :=
  labelled_rule cf1870bf8b4f025e5 c506505ea77394bb5 c3d2de6697a1a121b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c1d6d93e7bbafcd06) (by decide) (by decide)

theorem c9373fbe94ce4c1f6 : Universal (edge cf1870bf8b4f025e5) 33 :=
  PortOrder.by_crossing ([c5da8e8526ca4dac7, c84e198262edeaee8, c9d72c3e2a6bfb794] : List (Rule (edge cf1870bf8b4f025e5))).get ([ccf01a713a960299a, ca6522b4ef40a8efa] : List (PortOrder.Rule (edge cf1870bf8b4f025e5))).get 33 16 (by decide) (by decide) (by decide)

theorem s53r0t2 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 0 2) 33 :=
  SingleCatalog.placed _ cf1870bf8b4f025e5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c9373fbe94ce4c1f6) (by decide)

theorem c15b5dc02e426d403 : Universal (edge ca6249a731e2d5ded) 20 :=
  ScoreSeed.by_scores ([c0b4af6aa5f3e77dc, c9a458febacef8eb6, c7e6bd39acc3d1be1, c6c84be0488b3d62a] : List (Rule (edge ca6249a731e2d5ded))).get 20 9 14 (by decide) c64621ec1c0619959

theorem cae77bbb0a2dde2ee : Universal (edge c394d9baeb34c87d0) 20 :=
  combine_pieces c394d9baeb34c87d0 ca6249a731e2d5ded c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c15b5dc02e426d403) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def ca6b86d9b2b414382 : Rule (edge cbc926da01feba0e9) :=
  labelled_rule cbc926da01feba0e9 c394d9baeb34c87d0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @cae77bbb0a2dde2ee) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c569e2b198e38b611 : Universal (edge c26660f3368356356) 22 :=
  ScoreSeed.by_scores ([c68a1f5a448043335, c7512bd0db8fbba97, c055e99cec69152a7, c3f734f5502dafe53] : List (Rule (edge c26660f3368356356))).get 22 10 14 (by decide) c3cc58f8d8808ad52

theorem cf458072085bee6e0 : Universal (edge c4b8b8fa8e7b9d3e0) 22 :=
  combine_pieces c4b8b8fa8e7b9d3e0 c26660f3368356356 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 3 (by exact @c569e2b198e38b611) (by exact @c23283b870e88006f) (by decide) (by decide)

def ccea77327382bdf8a : Rule (edge cbc926da01feba0e9) :=
  labelled_rule cbc926da01feba0e9 c506505ea77394bb5 c4b8b8fa8e7b9d3e0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf458072085bee6e0) (by decide) (by decide)

theorem c06235c2fea86c45d : Universal (edge cbc926da01feba0e9) 35 :=
  PortOrder.by_crossing ([ca6b86d9b2b414382, ccea77327382bdf8a] : List (Rule (edge cbc926da01feba0e9))).get ([c6a87780998dc18a1, c287642161243ff7c] : List (PortOrder.Rule (edge cbc926da01feba0e9))).get 35 17 (by decide) (by decide) (by decide)

theorem s53r1t2 : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false 1 2) 35 :=
  SingleCatalog.placed _ cbc926da01feba0e9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c06235c2fea86c45d) (by decide)

theorem s53proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false r t)
    (29+2*r+2*t+s53cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c563b7ff8e4b5d719) 11 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s53cost r t)
  unfold s53cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s53r1t2 R ht
  exact s53tail r t _ (by omega) (by omega) R ht

noncomputable def s53 : SingleCatalog.Site :=
  ⟨"c16-132377373",c563b7ff8e4b5d719,11,false,s53cost,1,s53cap,fun r t => by exact @s53proved r t⟩

theorem c2c511f0384f417c4 : Universal (edge c5e825d7e4d67023f) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5e825d7e4d67023f))).get ([c62cccccf9cb113e5] : List (PortOrder.Rule (edge c5e825d7e4d67023f))).get 34 17 (by decide) (by decide) (by decide)

theorem ce597ec8ccf46aefb : Universal (edge cea6ad4374990c401) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cea6ad4374990c401))).get ([cd8c2ced4f8d5265c] : List (PortOrder.Rule (edge cea6ad4374990c401))).get 38 19 (by decide) (by decide) (by decide)

theorem c6cdd613886480021 : Universal (edge c0cf2d36372c0adee) 29 :=
  combine_pieces c0cf2d36372c0adee c64b35a2cbb4170d0 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    29 6 (by exact @c5afa8f0985d607da) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c3cbe723b63550e08 : Rule (edge ce5982be96e9f02e4) :=
  labelled_rule ce5982be96e9f02e4 c0cf2d36372c0adee c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    29 0 (by exact @c6cdd613886480021) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb688ce70ad8a99d0 : Universal (edge ce5982be96e9f02e4) 40 :=
  PortOrder.by_crossing ([c3cbe723b63550e08] : List (Rule (edge ce5982be96e9f02e4))).get ([c15715108429a880d] : List (PortOrder.Rule (edge ce5982be96e9f02e4))).get 40 20 (by decide) (by decide) (by decide)

theorem s105pruned (j e : ℕ) (small : 12+j<21) (enough : s105coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c051198d31f39f185) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8dbcdb4297f1d1e6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cd7c9d2628a38b8d3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce0f4a88799091d83 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ce3fad5e988a95137) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20a10f45453bad03 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c2df5a81c3162506e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5a6ed46865c19d75 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c75f3ac5cb958dc38) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca07930b790cdfca8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c06e043939e17d458) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5e825d7e4d67023f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2c511f0384f417c4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd144061d9712e90b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c691deafb8e501629) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cea6ad4374990c401 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce597ec8ccf46aefb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce5982be96e9f02e4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb688ce70ad8a99d0) (by omega)

theorem s105tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s105coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c56a6e71f0eecb950))) (p:=2) (edge c051198d31f39f185) {1} 3 ⟨s105labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c051198d31f39f185) {1} (by exact @c47cdbd7d0458cf87)
    (by omega) (by decide) (fun h => by exact @s105pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c85570ba240283939 : Universal (edge c60b9acd017f6a242) 18 :=
  combine_pieces c60b9acd017f6a242 c9121295efa35d0fa c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c085a0c15c84cfae4) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c0c5786c962038940 : Rule (edge c56a6e71f0eecb950) :=
  labelled_rule c56a6e71f0eecb950 c506505ea77394bb5 c60b9acd017f6a242 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c85570ba240283939) (by decide) (by decide)

theorem c40fb680fe1a7747e : Universal (edge c56a6e71f0eecb950) 29 :=
  ScoreSeed.by_scores ([c001cf19eebeecc2d, c0c5786c962038940] : List (Rule (edge c56a6e71f0eecb950))).get 29 12 17 (by decide) c1cdea13b5c963df4

theorem s105r0t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c56a6e71f0eecb950 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c40fb680fe1a7747e) (by decide)

theorem c78bea9284d05f28d : Universal (edge c70e5fac131af03b1) 20 :=
  combine_pieces c70e5fac131af03b1 c3c88f96167126a36 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @cf1d32556936ae0ec) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c670da5ea65fb53d2 : Rule (edge c3d23cf66df92ad67) :=
  labelled_rule c3d23cf66df92ad67 c506505ea77394bb5 c70e5fac131af03b1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c78bea9284d05f28d) (by decide) (by decide)

theorem c7f0918df222b06e7 : Universal (edge c3d23cf66df92ad67) 31 :=
  ScoreSeed.by_scores ([c97f1fe9c61420f52, ca0769439d5482e04, c670da5ea65fb53d2] : List (Rule (edge c3d23cf66df92ad67))).get 31 13 17 (by decide) c92ffdbd92fcafb8e

theorem s105r1t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c3d23cf66df92ad67 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c7f0918df222b06e7) (by decide)

theorem c1f10d7c96b75f1e6 : Universal (edge c12e318004844fdfa) 30 :=
  ScoreSeed.by_scores ([c1c1d1559f1954197, cee42fed291def674] : List (Rule (edge c12e318004844fdfa))).get 30 12 19 (by decide) c2c29500a20fce6bf

def c961d0801d1cf1845 : Rule (edge c9ae237a00434e3ce) :=
  labelled_rule c9ae237a00434e3ce c506505ea77394bb5 c12e318004844fdfa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @c1f10d7c96b75f1e6) (by decide) (by decide)

theorem c0b0b627eb6afe1b2 : Universal (edge c9ae237a00434e3ce) 33 :=
  ScoreSeed.by_scores ([c93b8394a62fb25f5, c35fcb86cce1895f4, c961d0801d1cf1845] : List (Rule (edge c9ae237a00434e3ce))).get 33 14 19 (by decide) c64166c6fdc014f83

theorem s105r2t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c9ae237a00434e3ce (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c0b0b627eb6afe1b2) (by decide)

theorem cc8cff1db9fdf3a33 : Universal (edge c9e5d9eadb8bd1cae) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9e5d9eadb8bd1cae))).get ([cea83af12a754cd2d] : List (PortOrder.Rule (edge c9e5d9eadb8bd1cae))).get 38 19 (by decide) (by decide) (by decide)

theorem s105r4t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 4 0) 38 :=
  SingleCatalog.placed _ c9e5d9eadb8bd1cae (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc8cff1db9fdf3a33) (by decide)

def c4a982774bf0cdfda : Rule (edge c4b578cc9f4ce5668) :=
  labelled_rule c4b578cc9f4ce5668 c7b313187356a2e38 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @cc6e6cd6c67f86f3b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb5e43587c4206a3e : Rule (edge c4b578cc9f4ce5668) :=
  labelled_rule c4b578cc9f4ce5668 c9fe7af279979e4ac c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    21 8 (by exact @cd78462ca8af6a3ea) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem c7e29b16f93793afe : Universal (edge cf111d1903bc04e22) 18 :=
  LeafCertificates.relabel cf111d1903bc04e22 c2ebd5386e956ec47 ([5, 6, 7, 8, 9, 0, 2, 1, 3, 4, 10, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @cca4d428581ce00fc) (by decide)

noncomputable def cdbdb535e687f8b43 : PortOrder.Rule (edge c4b578cc9f4ce5668) :=
  PortOrder.labelled c4b578cc9f4ce5668 (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 21 18 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd cf111d1903bc04e22 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd cf111d1903bc04e22 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @c7e29b16f93793afe) (by exact @c7227043c9b76d235))
    c013a9a2914c7ac34 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b578cc9f4ce5668.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd cf111d1903bc04e22 c506505ea77394bb5) p)) (c013a9a2914c7ac34 e.1) (c013a9a2914c7ac34 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

noncomputable def c6ebc291f4a1778fb : PortOrder.Rule (edge c4b578cc9f4ce5668) :=
  PortOrder.labelled c4b578cc9f4ce5668 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 19 0) (PortOrder.four 0 19 19 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7d02e1e1eabbd847 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c7d02e1e1eabbd847 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c127218f18a8302b2) (by exact @c7227043c9b76d235))
    cf27dacf65537c411 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4b578cc9f4ce5668.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c7d02e1e1eabbd847 c506505ea77394bb5) p)) (cf27dacf65537c411 e.1) (cf27dacf65537c411 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cfe8838b34594a73a : Universal (edge c4b578cc9f4ce5668) 39 :=
  PortOrder.by_crossing ([c4a982774bf0cdfda, cb5e43587c4206a3e] : List (Rule (edge c4b578cc9f4ce5668))).get ([cdbdb535e687f8b43, c46ab815985dbfcfc, c6ebc291f4a1778fb, cc1d5386b5ef34363] : List (PortOrder.Rule (edge c4b578cc9f4ce5668))).get 39 19 (by decide) (by decide) (by decide)

theorem s105r5t0 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 5 0) 39 :=
  SingleCatalog.placed _ c4b578cc9f4ce5668 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cfe8838b34594a73a) (by decide)

theorem cda724fcd4f2ba3f3 : Universal (edge c3267affb4f3bb906) 18 :=
  combine_pieces c3267affb4f3bb906 c19f46590ed0e3f09 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c63290fadca1d0c80) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c6c7b9970a3a14146 : Rule (edge c178cf110de70707b) :=
  labelled_rule c178cf110de70707b c506505ea77394bb5 c3267affb4f3bb906 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cda724fcd4f2ba3f3) (by decide) (by decide)

theorem cd7bd1fd7c2218104 : Universal (edge c178cf110de70707b) 31 :=
  ScoreSeed.by_scores ([c40e720a3aeaace0a, c6c7b9970a3a14146] : List (Rule (edge c178cf110de70707b))).get 31 13 17 (by decide) c78db29569d15fdc8

theorem s105r0t1 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 0 1) 31 :=
  SingleCatalog.placed _ c178cf110de70707b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd7bd1fd7c2218104) (by decide)

theorem caa038cd67b1712ed : Universal (edge c55180c7d9e69dc27) 18 :=
  LeafCertificates.relabel c55180c7d9e69dc27 c5b6959940f20ea2a ([0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 3, 7]).get true (by decide) (by decide) (by exact @c4b8bf982d73145d3) (by decide)

theorem cabedc3f76cbc5be9 : Universal (edge c9e175ed45764276e) 18 :=
  combine_pieces c9e175ed45764276e c55180c7d9e69dc27 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @caa038cd67b1712ed) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c1a860a317324f34b : Rule (edge c534d01f90cab0c2d) :=
  labelled_rule c534d01f90cab0c2d c506505ea77394bb5 c9e175ed45764276e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cabedc3f76cbc5be9) (by decide) (by decide)

theorem c0824fb3098764931 : Universal (edge c534d01f90cab0c2d) 30 :=
  ScoreSeed.by_scores ([c6caf5c462ba90aaa, c1a860a317324f34b] : List (Rule (edge c534d01f90cab0c2d))).get 30 12 17 (by decide) cfdf6110c539c953f

def c5f7ccf9ecc22cab8 : Rule (edge c897fe11705762e49) :=
  labelled_rule c897fe11705762e49 c506505ea77394bb5 c534d01f90cab0c2d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @c0824fb3098764931) (by decide) (by decide)

theorem ca9d46539d930bda6 : Universal (edge c897fe11705762e49) 33 :=
  ScoreSeed.by_scores ([c953f239f2ad85058, c588931cb4f1047ee, c5f7ccf9ecc22cab8] : List (Rule (edge c897fe11705762e49))).get 33 14 18 (by decide) ccc6da14ce628dfc5

theorem s105r1t1 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 1 1) 33 :=
  SingleCatalog.placed _ c897fe11705762e49 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca9d46539d930bda6) (by decide)

theorem cebb59c259adb4a45 : Universal (edge c9b749ce10ec9c876) 22 :=
  combine_pieces c9b749ce10ec9c876 c5e78e6e7f63af63b c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c2b96151a0144730e) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cbe8c80a972ecd065 : Rule (edge c0ae2db9b27b12abb) :=
  labelled_rule c0ae2db9b27b12abb c506505ea77394bb5 c9b749ce10ec9c876 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cebb59c259adb4a45) (by decide) (by decide)

theorem c7229099cd6ba8007 : Universal (edge c0ae2db9b27b12abb) 35 :=
  ScoreSeed.by_scores ([c355f2fdfb5704a0a, c9c8041c5f67ab1b2, cbe8c80a972ecd065] : List (Rule (edge c0ae2db9b27b12abb))).get 35 15 20 (by decide) c2fe7e1efd6408272

theorem s105r2t1 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 2 1) 35 :=
  SingleCatalog.placed _ c0ae2db9b27b12abb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c7229099cd6ba8007) (by decide)

def ce366a9dd25d9a882 : Rule (edge c37f6d47999416360) :=
  labelled_rule c37f6d47999416360 ca68fe9016f97bd60 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cd4167844366c6841) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6cc1a4ea25259657 : Universal (edge c2f825b9f70e74f60) 22 :=
  LeafCertificates.relabel c2f825b9f70e74f60 ccf8bac45710f7ac1 ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13, 14]).get false (by decide) (by decide) (by exact @c0e4525e321e16e49) (by decide)

theorem ce005ffe43faaacd5 : Universal (edge cc89fd38e27db90e3) 22 :=
  combine_pieces cc89fd38e27db90e3 c2f825b9f70e74f60 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c6cc1a4ea25259657) (by exact @c066a270a282d42d0) (by decide) (by decide)

def ce63f8ea5b874ee53 : Rule (edge c37f6d47999416360) :=
  labelled_rule c37f6d47999416360 c506505ea77394bb5 cc89fd38e27db90e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce005ffe43faaacd5) (by decide) (by decide)

theorem c2b9b647f1bb22687 : Universal (edge c37f6d47999416360) 37 :=
  ScoreSeed.by_scores ([ce366a9dd25d9a882, ce63f8ea5b874ee53] : List (Rule (edge c37f6d47999416360))).get 37 16 21 (by decide) c094952fd59c96cdc

theorem s105r3t1 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 3 1) 37 :=
  SingleCatalog.placed _ c37f6d47999416360 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c2b9b647f1bb22687) (by decide)

theorem c717d31bce62a1c45 : Universal (edge c286dd2cd567f53db) 18 :=
  LeafCertificates.relabel c286dd2cd567f53db ca7164b7eb6d84c41 ([1, 0, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11]).get true (by decide) (by decide) (by exact @c7dba6217607bb3f7) (by decide)

theorem ca5e5d1fbbf610a3c : Universal (edge c50c79359f192f178) 18 :=
  combine_pieces c50c79359f192f178 c286dd2cd567f53db c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c717d31bce62a1c45) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c4dc2f05f3115066b : Rule (edge c6eb19e1189bfc3c5) :=
  labelled_rule c6eb19e1189bfc3c5 c506505ea77394bb5 c50c79359f192f178 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca5e5d1fbbf610a3c) (by decide) (by decide)

theorem ca955c787b9456028 : Universal (edge c6eb19e1189bfc3c5) 31 :=
  ScoreSeed.by_scores ([c8ce3087ec24256be, c4dc2f05f3115066b] : List (Rule (edge c6eb19e1189bfc3c5))).get 31 13 17 (by decide) c1acd913f954c28e6

def c58ffcc8c8e8bb5d0 : Rule (edge ceaa33dc9d58064fd) :=
  labelled_rule ceaa33dc9d58064fd c506505ea77394bb5 c6eb19e1189bfc3c5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 31 (by exact @c7227043c9b76d235) (by exact @ca955c787b9456028) (by decide) (by decide)

theorem c7d83d1bbdbfcfb3a : Universal (edge ceaa33dc9d58064fd) 33 :=
  ScoreSeed.by_scores ([cdc89b11fd919cb5b, ce569261e5f086220, c58ffcc8c8e8bb5d0] : List (Rule (edge ceaa33dc9d58064fd))).get 33 14 18 (by decide) cc3feff1cbd2a0fab

theorem s105r0t2 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 0 2) 33 :=
  SingleCatalog.placed _ ceaa33dc9d58064fd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c7d83d1bbdbfcfb3a) (by decide)

theorem cdab30e630095e415 : Universal (edge c40e610fa993eacef) 20 :=
  LeafCertificates.relabel c40e610fa993eacef ca6249a731e2d5ded ([1, 0, 6, 7, 8, 9, 10, 2, 3, 4, 5, 11, 12, 13]).get false (by decide) (by decide) (by exact @c15b5dc02e426d403) (by decide)

theorem c09ed2994bd6122e0 : Universal (edge cc17565c4543763d5) 20 :=
  combine_pieces cc17565c4543763d5 c40e610fa993eacef c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cdab30e630095e415) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cea995a241ca7e78a : Rule (edge cef1a083b8ffad7f5) :=
  labelled_rule cef1a083b8ffad7f5 c506505ea77394bb5 cc17565c4543763d5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c09ed2994bd6122e0) (by decide) (by decide)

theorem c520d7cc3e985be43 : Universal (edge cef1a083b8ffad7f5) 35 :=
  ScoreSeed.by_scores ([c724b42b73260b62b, cea995a241ca7e78a] : List (Rule (edge cef1a083b8ffad7f5))).get 35 15 19 (by decide) cd6b87815f31d7bab

theorem s105r1t2 : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false 1 2) 35 :=
  SingleCatalog.placed _ cef1a083b8ffad7f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c520d7cc3e985be43) (by decide)

theorem s105proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false r t)
    (29+2*r+2*t+s105cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c56a6e71f0eecb950) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s105cost r t)
  unfold s105cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s105r1t2 R ht
  exact s105tail r t _ (by omega) (by omega) R ht

noncomputable def s105 : SingleCatalog.Site :=
  ⟨"c16-327287760",c56a6e71f0eecb950,2,false,s105cost,1,s105cap,fun r t => by exact @s105proved r t⟩

def c2b17818dda0bb70e : Rule (edge cb61b00cc9eb67493) :=
  labelled_rule cb61b00cc9eb67493 c4781a4657d72e7b6 c11da3c342c51921d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @ce8284682b9f42641) (by decide) (by decide)

def cf6611f1767098442 : Rule (edge cb61b00cc9eb67493) :=
  labelled_rule cb61b00cc9eb67493 c506505ea77394bb5 ca6f4fe42c082c9cd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c086d56186ef6cc4d) (by decide) (by decide)

theorem c4e2c3fa9a6779bc9 : Universal (edge cb61b00cc9eb67493) 29 :=
  ScoreSeed.by_scores ([c86eaac13e8897c60, c2b17818dda0bb70e, cf6611f1767098442] : List (Rule (edge cb61b00cc9eb67493))).get 29 12 15 (by decide) c159a755661edb80b

theorem s106r0t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 0 0) 29 :=
  SingleCatalog.placed _ cb61b00cc9eb67493 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4e2c3fa9a6779bc9) (by decide)

def c7478d5ccc73baee3 : Rule (edge c26af474c4c081179) :=
  labelled_rule c26af474c4c081179 c506505ea77394bb5 c16d8be526e50974d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7539c5f408dff13d) (by decide) (by decide)

theorem c00cd8a7cce0a7202 : Universal (edge c26af474c4c081179) 31 :=
  ScoreSeed.by_scores ([c5a95a21eadedef52, c7478d5ccc73baee3] : List (Rule (edge c26af474c4c081179))).get 31 13 17 (by decide) c849cffce7836519a

theorem s106r1t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c26af474c4c081179 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c00cd8a7cce0a7202) (by decide)

def c52372c8c98851d8f : Rule (edge c67f923d1ac9619eb) :=
  labelled_rule c67f923d1ac9619eb c506505ea77394bb5 cc6542e256ccf4223 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c8d89a92a5a20d24b) (by decide) (by decide)

theorem cba98ec33b4adda1d : Universal (edge c67f923d1ac9619eb) 33 :=
  ScoreSeed.by_scores ([cfa3b051109e6d9c1, c52372c8c98851d8f] : List (Rule (edge c67f923d1ac9619eb))).get 33 14 18 (by decide) ce80cd8adde263f93

theorem s106r2t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c67f923d1ac9619eb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cba98ec33b4adda1d) (by decide)

def c4b08c4e93b873463 : Rule (edge c0bc12ef44ced6392) :=
  labelled_rule c0bc12ef44ced6392 c506505ea77394bb5 c546f06705d65fce9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cb27704fb8d04b9a1) (by decide) (by decide)

theorem c70a6c1d5d6b82533 : Universal (edge c0bc12ef44ced6392) 35 :=
  ScoreSeed.by_scores ([c8334564c6b85b8cd, c4b08c4e93b873463] : List (Rule (edge c0bc12ef44ced6392))).get 35 15 20 (by decide) cc99125c50c55e17e

theorem s106r3t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 3 0) 35 :=
  SingleCatalog.placed _ c0bc12ef44ced6392 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c70a6c1d5d6b82533) (by decide)

def c34b8b5cdec43a9cc : Rule (edge cc825d6ec5e2e573e) :=
  labelled_rule cc825d6ec5e2e573e c65ac1fbde5212c2f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c37f6003df2dd85b0) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2133515d443dd4c8 : Universal (edge c2b10106cd987f30d) 23 :=
  by_window ([c91dff288501ececf, c3d44a6b914aa2f3c] : List (Rule (edge c2b10106cd987f30d))).get 23 9 0 (by decide) (by decide)

theorem caca7551022c99744 : Universal (edge c5eba6368db130f74) 23 :=
  combine_pieces c5eba6368db130f74 c2b10106cd987f30d c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c2133515d443dd4c8) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c1293d5eab295b63b : Rule (edge cc825d6ec5e2e573e) :=
  labelled_rule cc825d6ec5e2e573e c506505ea77394bb5 c5eba6368db130f74 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @caca7551022c99744) (by decide) (by decide)

def cd10da644735855cc : Rule (edge cc825d6ec5e2e573e) :=
  labelled_rule cc825d6ec5e2e573e c6937884a43936b10 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    20 7 (by exact @ccecacbe6d3ed302e) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem cc91165b40bf2a0b8 : Universal (edge cc825d6ec5e2e573e) 37 :=
  ScoreSeed.by_scores ([c34b8b5cdec43a9cc, c1293d5eab295b63b, cd10da644735855cc] : List (Rule (edge cc825d6ec5e2e573e))).get 37 17 22 (by decide) c392740aa64f02617

theorem s106r4t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 4 0) 37 :=
  SingleCatalog.placed _ cc825d6ec5e2e573e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc91165b40bf2a0b8) (by decide)

def cc15aefa9693e6f64 : Rule (edge ca13255be86a05391) :=
  labelled_rule ca13255be86a05391 c506505ea77394bb5 c7344b29d2c41a2e5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c8bc8971256d248cf) (by decide) (by decide)

theorem cec9231f4ab1b8c31 : Universal (edge ca13255be86a05391) 31 :=
  ScoreSeed.by_scores ([c12b292391c9608ec, c46b47772343844d2, cc15aefa9693e6f64] : List (Rule (edge ca13255be86a05391))).get 31 13 16 (by decide) ce47d1a1c483c44ab

theorem s106r0t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 0 1) 31 :=
  SingleCatalog.placed _ ca13255be86a05391 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cec9231f4ab1b8c31) (by decide)

theorem c0541cadb5fb62505 : Universal (edge cb9a8957b411afdaf) 33 :=
  ScoreSeed.by_scores ([c70a8a65a2bd28284, c461f749311ed18bf] : List (Rule (edge cb9a8957b411afdaf))).get 33 14 18 (by decide) c68c0ac0f09e09add

theorem s106r1t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 1 1) 33 :=
  SingleCatalog.placed _ cb9a8957b411afdaf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c0541cadb5fb62505) (by decide)

def c1a55e2d90589885d : Rule (edge ce22a06ef48cb74f7) :=
  labelled_rule ce22a06ef48cb74f7 c506505ea77394bb5 c61dd1ed9f2ebb37b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c6a67445a105165e9) (by decide) (by decide)

theorem c825ebe80d1b3e6da : Universal (edge ce22a06ef48cb74f7) 35 :=
  ScoreSeed.by_scores ([c7434db2e29ab5559, c1a55e2d90589885d] : List (Rule (edge ce22a06ef48cb74f7))).get 35 15 19 (by decide) c99a15f4b3784ae40

theorem s106r2t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 2 1) 35 :=
  SingleCatalog.placed _ ce22a06ef48cb74f7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c825ebe80d1b3e6da) (by decide)

theorem c78671b70145aef83 : Universal (edge c53bbd57c0fe3a80e) 33 :=
  ScoreSeed.by_scores ([ca8ecebd6da0fef51, cc3f304ce8e0ec743] : List (Rule (edge c53bbd57c0fe3a80e))).get 33 14 18 (by decide) cb9d290e0207d577b

theorem s106r0t2 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false 0 2) 33 :=
  SingleCatalog.placed _ c53bbd57c0fe3a80e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c78671b70145aef83) (by decide)

theorem s106proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false r t)
    (29+2*r+2*t+s106cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cb61b00cc9eb67493) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s106cost r t)
  unfold s106cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s106r0t2 R ht
  exact s106tail r t _ (by omega) (by omega) R ht

noncomputable def s106 : SingleCatalog.Site :=
  ⟨"c16-327287763",cb61b00cc9eb67493,2,false,s106cost,0,s106cap,fun r t => by exact @s106proved r t⟩

theorem s107pruned (j e : ℕ) (small : 12+j<20) (enough : s107coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cb6e597e953746753) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7668d0b29edbfcf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7b6d87f6c1406f99) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c111cb4807f0e9d90 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c6916607482f6f378) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc150f8609ae7d8a6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c47f8b81a5cbbeab0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c56a6e71f0eecb950 (Sum.elim (Option.elim · 12 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c40fb680fe1a7747e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9e5e44fbfaab0ccc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cfcb0b5c964c2203e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1478bb89d3d9812a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c91d68921f612199f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cedb30dbd83d38352 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cb40662836495ae80) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2a86693c7fa52b54 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd9ae5cdf4e867ef9) (by omega)

theorem s107tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s107coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cb61b00cc9eb67493)) (p:=12) (edge cb6e597e953746753) {0} 3 ⟨s107labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cb6e597e953746753) {0} (by exact @ce642308bd1999bf5)
    (by omega) (by decide) (fun h => by exact @s107pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s107r0t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cb61b00cc9eb67493 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4e2c3fa9a6779bc9) (by decide)

theorem cb705638079e15037 : Universal (edge ca7709a376128da87) 18 :=
  by_window ([c076d0d4899335ba3, cfeab828cf033d4d5, cb5008af5c5fa7f05] : List (Rule (edge ca7709a376128da87))).get 18 0 9 (by decide) (by decide)

theorem c5f5115f1ced5081c : Universal (edge c79662d65cecd3666) 18 :=
  combine_pieces c79662d65cecd3666 ca7709a376128da87 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @cb705638079e15037) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c5d6f1900f5655009 : Rule (edge cf4277a98edca5bf3) :=
  labelled_rule cf4277a98edca5bf3 c506505ea77394bb5 c79662d65cecd3666 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5f5115f1ced5081c) (by decide) (by decide)

theorem c6b5c23c8765dd891 : Universal (edge cf4277a98edca5bf3) 31 :=
  ScoreSeed.by_scores ([cc05d2fde4647f3e9, c5d6f1900f5655009] : List (Rule (edge cf4277a98edca5bf3))).get 31 13 17 (by decide) c1d4fc87e88f68ba6

theorem s107r1t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cf4277a98edca5bf3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c6b5c23c8765dd891) (by decide)

def cdb236f3f878c2d9a : Rule (edge c5c31aea281139da5) :=
  labelled_rule c5c31aea281139da5 c506505ea77394bb5 cc563efbdd6a6489d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c3bd09559a406c71b) (by decide) (by decide)

theorem c966f2e48d718a141 : Universal (edge c5c31aea281139da5) 33 :=
  ScoreSeed.by_scores ([c065b7c26e8b7533a, cdb236f3f878c2d9a] : List (Rule (edge c5c31aea281139da5))).get 33 14 18 (by decide) c8da67c9c75be70f6

theorem s107r2t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c5c31aea281139da5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c966f2e48d718a141) (by decide)

theorem c100a694c25eda2ea : Universal (edge c40bb3ec113f226c6) 20 :=
  combine_pieces c40bb3ec113f226c6 ce2e373aa10311060 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @ce48b361e43889606) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c3ae2d161fde8438d : Rule (edge ca7497f5eabbd9dc4) :=
  labelled_rule ca7497f5eabbd9dc4 c506505ea77394bb5 c40bb3ec113f226c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c100a694c25eda2ea) (by decide) (by decide)

theorem c881b690eb10ed5d6 : Universal (edge ca7497f5eabbd9dc4) 35 :=
  ScoreSeed.by_scores ([c37eb826dd0b7bd0e, c3ae2d161fde8438d] : List (Rule (edge ca7497f5eabbd9dc4))).get 35 15 19 (by decide) cac9f6cc736a45473

theorem s107r3t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ca7497f5eabbd9dc4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c881b690eb10ed5d6) (by decide)

def c6f73330e9f0c906e : Rule (edge c776f1bd960a6a656) :=
  labelled_rule c776f1bd960a6a656 c4781a4657d72e7b6 c5b760c13eac32786 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @c57731114b7bd23eb) (by decide) (by decide)

theorem cc28f6ba2ccb3dbf4 : Universal (edge c776f1bd960a6a656) 22 :=
  by_window ([c6f73330e9f0c906e, c0756f7691b8e474f] : List (Rule (edge c776f1bd960a6a656))).get 22 1 9 (by decide) (by decide)

theorem cebdd987bf121d4ba : Universal (edge cd60d7f467feda9f1) 22 :=
  combine_pieces cd60d7f467feda9f1 c776f1bd960a6a656 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @cc28f6ba2ccb3dbf4) (by exact @c066a270a282d42d0) (by decide) (by decide)

def ccf33ecacdd251fb2 : Rule (edge c30a055d82c887805) :=
  labelled_rule c30a055d82c887805 c506505ea77394bb5 cd60d7f467feda9f1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cebdd987bf121d4ba) (by decide) (by decide)

def ce57ca233cf52ab12 : Rule (edge c30a055d82c887805) :=
  labelled_rule c30a055d82c887805 c8fc51f7eb37c7936 cb6e597e953746753 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @ce642308bd1999bf5) (by decide) (by decide)

theorem cc086f38ac00f60f7 : Universal (edge c30a055d82c887805) 37 :=
  ScoreSeed.by_scores ([c05d7b89c216cb165, ccf33ecacdd251fb2, ce57ca233cf52ab12] : List (Rule (edge c30a055d82c887805))).get 37 16 19 (by decide) c141171e85426abad

theorem s107r4t0 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c30a055d82c887805 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc086f38ac00f60f7) (by decide)

theorem c747c86eae22a1769 : Universal (edge c1ecc2ccba37d0bef) 17 :=
  combine_pieces c1ecc2ccba37d0bef c621f1b8dec3b6b66 c3e2c7fa60d5aaeb4 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @c9e76f141fc8457b3) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def cad0fdbd61768dac6 : Rule (edge c15fcf9a07ac1bf26) :=
  labelled_rule c15fcf9a07ac1bf26 c4781a4657d72e7b6 c1ecc2ccba37d0bef ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c747c86eae22a1769) (by decide) (by decide)

def c17e95580ce139e35 : Rule (edge ca6f2650024c4d005) :=
  labelled_rule ca6f2650024c4d005 c506505ea77394bb5 c8de9c400c641a666 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c052ebfc00b0b1c8e) (by decide) (by decide)

theorem ca81696237561a767 : Universal (edge ca6f2650024c4d005) 17 :=
  ScoreSeed.by_scores ([c94a4e15d0a5a5bc7, c6629f09e2e1f8caf, c6a4c45416a14bdc7, ccfbbd222d9c944db, c17e95580ce139e35] : List (Rule (edge ca6f2650024c4d005))).get 17 6 8 (by decide) c0f9ba19e46939ba1

theorem c22e8e368521fb6bd : Universal (edge c33c1daae6202a8d9) 18 :=
  combine_pieces c33c1daae6202a8d9 ca6f2650024c4d005 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 6 (by exact @ca81696237561a767) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cd1c07523c1766e7f : Rule (edge c15fcf9a07ac1bf26) :=
  labelled_rule c15fcf9a07ac1bf26 c506505ea77394bb5 c33c1daae6202a8d9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c22e8e368521fb6bd) (by decide) (by decide)

theorem c71f45cceb04b8f50 : Universal (edge c15fcf9a07ac1bf26) 31 :=
  PortOrder.by_crossing ([cad0fdbd61768dac6, cd1c07523c1766e7f] : List (Rule (edge c15fcf9a07ac1bf26))).get ([cecccedb12f3f09ba, ce09692daaf5f9aad] : List (PortOrder.Rule (edge c15fcf9a07ac1bf26))).get 31 15 (by decide) (by decide) (by decide)

theorem s107r0t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c15fcf9a07ac1bf26 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c71f45cceb04b8f50) (by decide)

theorem cb6bb1346a5e26ac7 : Universal (edge c197fc08ec2b52e62) 18 :=
  LeafCertificates.relabel c197fc08ec2b52e62 c9e175ed45764276e ([1, 6, 7, 8, 9, 0, 10, 11, 12, 13, 2, 3, 4, 5, 14, 15]).get true (by decide) (by decide) (by exact @cabedc3f76cbc5be9) (by decide)

def c0170d4dd3c6029bf : Rule (edge cadde8a105fbac48b) :=
  labelled_rule cadde8a105fbac48b c4781a4657d72e7b6 c197fc08ec2b52e62 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @cb6bb1346a5e26ac7) (by decide) (by decide)

theorem ce513addd355c8e78 : Universal (edge cadde8a105fbac48b) 33 :=
  PortOrder.by_crossing ([c0170d4dd3c6029bf] : List (Rule (edge cadde8a105fbac48b))).get ([c292592b2e53ac92e, cdfa3c53ae458017f, c082fa53b2878a63d] : List (PortOrder.Rule (edge cadde8a105fbac48b))).get 33 16 (by decide) (by decide) (by decide)

theorem s107r1t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cadde8a105fbac48b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce513addd355c8e78) (by decide)

theorem c1b7da7562ebef91e : Universal (edge c91bef24b5f12e899) 20 :=
  combine_pieces c91bef24b5f12e899 c0755facb572804fa c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 6 (by exact @cb220e4ced1eb3141) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c8f93c1508c8040e9 : Rule (edge c26fac26e238bb52f) :=
  labelled_rule c26fac26e238bb52f c506505ea77394bb5 c91bef24b5f12e899 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1b7da7562ebef91e) (by decide) (by decide)

theorem cd0a14e44f1551c77 : Universal (edge c26fac26e238bb52f) 35 :=
  ScoreSeed.by_scores ([c20ee6a58c1d481f4, c8f93c1508c8040e9] : List (Rule (edge c26fac26e238bb52f))).get 35 15 19 (by decide) c39d0a101d8eea94a

theorem s107r2t1 : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c26fac26e238bb52f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cd0a14e44f1551c77) (by decide)

theorem s107proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true r t)
    (29+2*r+2*t+s107cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cb61b00cc9eb67493) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s107cost r t)
  unfold s107cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s107r0t2 R ht
  exact s107tail r t _ (by omega) (by omega) R ht

noncomputable def s107 : SingleCatalog.Site :=
  ⟨"c16-327287763",cb61b00cc9eb67493,12,true,s107cost,0,s107cap,fun r t => by exact @s107proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

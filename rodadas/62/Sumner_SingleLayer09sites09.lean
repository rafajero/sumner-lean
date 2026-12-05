import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x08
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x06
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x03
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x05
import Sumner_SingleLayer05x03
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x02
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c2c5f12bbf7600d92 : Rule (edge cc631f313b6c96326) :=
  labelled_rule cc631f313b6c96326 c506505ea77394bb5 ce006ca23d9dc8f9f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c19a3bd909ecd62d5) (by decide) (by decide)

theorem cd889ed7c983d65be : Universal (edge cc631f313b6c96326) 28 :=
  by_window ([c6d229bd692c89827, c2c5f12bbf7600d92] : List (Rule (edge cc631f313b6c96326))).get 28 0 13 (by decide) (by decide)

def c72a90c4d4a864cc9 : Rule (edge c4ddeab5ec406664f) :=
  labelled_rule c4ddeab5ec406664f c506505ea77394bb5 c2e96e440e9cebc74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c80b50b568d6c1c9b) (by decide) (by decide)

theorem c54ee0bd1c8a4d5dc : Universal (edge c4ddeab5ec406664f) 30 :=
  by_window ([c72a90c4d4a864cc9, c0795a085ffb30570] : List (Rule (edge c4ddeab5ec406664f))).get 30 0 13 (by decide) (by decide)

def cbf896bcbbc8b028a : Rule (edge cbb45815e1642a103) :=
  labelled_rule cbb45815e1642a103 c506505ea77394bb5 c054c3c7f2f9a5b3e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c614a77a8f99b0148) (by decide) (by decide)

theorem cb8d2d06a2e61c987 : Universal (edge cbb45815e1642a103) 32 :=
  by_window ([cbf896bcbbc8b028a, cf8d5a4132b4021ab] : List (Rule (edge cbb45815e1642a103))).get 32 0 13 (by decide) (by decide)

def cdebe839e1a61bdfb : Rule (edge c19ac34c87b1bcf5d) :=
  labelled_rule c19ac34c87b1bcf5d c506505ea77394bb5 c0ee03934bdf05978 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c4eb0bba6e310b407) (by decide) (by decide)

theorem c8a3738b9ab4299ca : Universal (edge c19ac34c87b1bcf5d) 34 :=
  by_window ([cdebe839e1a61bdfb, c35bf0666984f9669] : List (Rule (edge c19ac34c87b1bcf5d))).get 34 0 13 (by decide) (by decide)

theorem s5pruned (j e : ℕ) (small : 12+j<18) (enough : s5coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c5b6959940f20ea2a) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c241b2d77a6336f31 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cbf3882e18ecb6896) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccf2965b63d7142c0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c40a14be925c0cb2e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc631f313b6c96326 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd889ed7c983d65be) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4ddeab5ec406664f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c54ee0bd1c8a4d5dc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbb45815e1642a103 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb8d2d06a2e61c987) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c19ac34c87b1bcf5d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c8a3738b9ab4299ca) (by omega)

theorem s5tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s5coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cfc24130867a3bf99)) (p:=12) (edge c5b6959940f20ea2a) {0} 3 ⟨s5labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c5b6959940f20ea2a) {0} (by exact @c4b8bf982d73145d3)
    (by omega) (by decide) (fun h => by exact @s5pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cbe562ed51b6df67f : Universal (edge cca4bd7d524cb7402) 14 :=
  combine_pieces cca4bd7d524cb7402 cf52e5ef3b1ee2c17 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9]).get
    14 3 (by exact @cb967951c2b242eb0) (by exact @c23283b870e88006f) (by decide) (by decide)

def c487496fd938ca0c2 : Rule (edge c5abc208eadbe19e0) :=
  labelled_rule c5abc208eadbe19e0 cca4bd7d524cb7402 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    14 0 (by exact @cbe562ed51b6df67f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c328e93065ecb1c97 : Rule (edge cd2c769f70304d31f) :=
  labelled_rule cd2c769f70304d31f c506505ea77394bb5 c46321daa037d31b8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ca0f4e51834aec046) (by decide) (by decide)

theorem cd41af173a9a2f681 : Universal (edge cd2c769f70304d31f) 16 :=
  by_window ([ca47eae07a4be9700, c2da22482f2ab8598, c328e93065ecb1c97] : List (Rule (edge cd2c769f70304d31f))).get 16 0 8 (by decide) (by decide)

def cc281bfc814a559fd : Rule (edge cebd126fbae479617) :=
  labelled_rule cebd126fbae479617 c506505ea77394bb5 cd2c769f70304d31f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd41af173a9a2f681) (by decide) (by decide)

theorem c62caa43fbc2ae360 : Universal (edge cebd126fbae479617) 18 :=
  by_window ([c14098edaaef63556, c525466943c501898, cc281bfc814a559fd] : List (Rule (edge cebd126fbae479617))).get 18 0 9 (by decide) (by decide)

def cbf3f9b3c28987478 : Rule (edge cd6fb8952e465ed71) :=
  labelled_rule cd6fb8952e465ed71 c506505ea77394bb5 cebd126fbae479617 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c62caa43fbc2ae360) (by decide) (by decide)

theorem cae0c7ac1e59b93e8 : Universal (edge cd6fb8952e465ed71) 20 :=
  ScoreSeed.by_scores ([c5aed5b16386b1495, c1481b85e0f33d4bd, c6368fe9d917d0b2a, cbf3f9b3c28987478] : List (Rule (edge cd6fb8952e465ed71))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge cd6fb8952e465ed71) (E:=edge c17cb8a6cc6a98376) (by decide) c0c5643f198038692 (by decide))

def cb4b88b063f958bf9 : Rule (edge c5abc208eadbe19e0) :=
  labelled_rule c5abc208eadbe19e0 c506505ea77394bb5 cd6fb8952e465ed71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cae0c7ac1e59b93e8) (by decide) (by decide)

theorem c8405786a18a0125b : Universal (edge c5abc208eadbe19e0) 22 :=
  ScoreSeed.by_scores ([c487496fd938ca0c2, c687f87420fcdcea5, cb4b88b063f958bf9, c2f180b8d2d77b23f] : List (Rule (edge c5abc208eadbe19e0))).get 22 8 11 (by decide) (PortOrder.turn_middle (D:=edge c5abc208eadbe19e0) (E:=edge ccc7a4bb3abc2ea25) (by decide) c7c7e91f710d42847 (by decide))

def c483cb4547a3b7d11 : Rule (edge cc3f6d0ec64316576) :=
  labelled_rule cc3f6d0ec64316576 c506505ea77394bb5 c5abc208eadbe19e0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8405786a18a0125b) (by decide) (by decide)

theorem cbb32b90b51568210 : Universal (edge cc3f6d0ec64316576) 24 :=
  ScoreSeed.by_scores ([c2b9a37a993113a06, c5f779d879fedf355, c483cb4547a3b7d11, ce9f9d311ad6d93a0] : List (Rule (edge cc3f6d0ec64316576))).get 24 8 12 (by decide) (PortOrder.turn_middle (D:=edge cc3f6d0ec64316576) (E:=edge ce97721299d538240) (by decide) cde089ea2991e0970 (by decide))

def c1740916db5d220bf : Rule (edge cfc24130867a3bf99) :=
  labelled_rule cfc24130867a3bf99 c506505ea77394bb5 cc3f6d0ec64316576 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cbb32b90b51568210) (by decide) (by decide)

theorem c914d0db0fc74eb55 : Universal (edge cfc24130867a3bf99) 29 :=
  by_window ([c93ae664bbe7c882b, c1740916db5d220bf, cc58d5f4a708390a5] : List (Rule (edge cfc24130867a3bf99))).get 29 0 13 (by decide) (by decide)

theorem s5r0t0 : Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cfc24130867a3bf99 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c914d0db0fc74eb55) (by decide)

theorem c52eedbb791818e26 : Universal (edge cc4c67626852e5eb2) 16 :=
  combine_pieces cc4c67626852e5eb2 cfa47746d72b8ad08 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @c5d053110960ae2e8) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c3d877074ac829bc6 : Rule (edge c81bc31c65a8e673a) :=
  labelled_rule c81bc31c65a8e673a c318e866e782d32cc cc4c67626852e5eb2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c52eedbb791818e26) (by decide) (by decide)

theorem c68e28c91853dbb91 : Universal (edge c81bc31c65a8e673a) 22 :=
  by_window ([cbdbbbeee33c84c48, c3d877074ac829bc6, c7718e3deccfb5bfa] : List (Rule (edge c81bc31c65a8e673a))).get 22 2 9 (by decide) (by decide)

def c08570b830f10a0fc : Rule (edge c62f73e3b780ee5c4) :=
  labelled_rule c62f73e3b780ee5c4 c506505ea77394bb5 c81bc31c65a8e673a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c68e28c91853dbb91) (by decide) (by decide)

theorem ce63e2f35c0f9482d : Universal (edge c62f73e3b780ee5c4) 24 :=
  by_window ([c2e84a5b1d88dd681, c4939f6dc82402976, c08570b830f10a0fc] : List (Rule (edge c62f73e3b780ee5c4))).get 24 0 11 (by decide) (by decide)

def c9b8bf82d12474f28 : Rule (edge cf062b4782c26e389) :=
  labelled_rule cf062b4782c26e389 c506505ea77394bb5 c62f73e3b780ee5c4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ce63e2f35c0f9482d) (by decide) (by decide)

theorem c7fdd888d4b09a0d1 : Universal (edge cf062b4782c26e389) 27 :=
  by_window ([c9e134958bd3f5c10, c8ea43df130be3d18, c9b8bf82d12474f28] : List (Rule (edge cf062b4782c26e389))).get 27 0 12 (by decide) (by decide)

def cada85d641e051152 : Rule (edge cba16f3c860142b28) :=
  labelled_rule cba16f3c860142b28 c506505ea77394bb5 cf062b4782c26e389 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c7fdd888d4b09a0d1) (by decide) (by decide)

theorem ca141c0b14dec8483 : Universal (edge cba16f3c860142b28) 31 :=
  by_window ([c3efd7ada9930b497, cada85d641e051152, c669448504c8c8b3d] : List (Rule (edge cba16f3c860142b28))).get 31 0 13 (by decide) (by decide)

theorem s5r1t0 : Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cba16f3c860142b28 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ca141c0b14dec8483) (by decide)

theorem s5r2t0 : Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c60bb6e84eaa0addb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb8824d394dcae1d3) (by decide)

def c8739d437a0c248a1 : Rule (edge cf8730a5135295691) :=
  labelled_rule cf8730a5135295691 c333a878e83ea8d96 c1a00d78a2db6f17b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c87444b5e0c0d96d2) (by decide) (by decide)

theorem cdb3e063e090e82d2 : Universal (edge cf8730a5135295691) 31 :=
  by_window ([c4947703563178e4b, c8739d437a0c248a1] : List (Rule (edge cf8730a5135295691))).get 31 3 13 (by decide) (by decide)

theorem s5r0t1 : Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cf8730a5135295691 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cdb3e063e090e82d2) (by decide)

theorem s5proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true r t)
    (29+2*r+2*t+s5cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cfc24130867a3bf99) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s5cost r t)
  unfold s5cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s5r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s5r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s5r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s5r0t1 R ht
  exact s5tail r t _ (by omega) (by omega) R ht

noncomputable def s5 : SingleCatalog.Site :=
  ⟨"c16-028354079",cfc24130867a3bf99,12,true,s5cost,0,s5cap,fun r t => by exact @s5proved r t⟩

theorem c5b9fdbbe61b8cb2c : Universal (edge c4f57d2f458923b0d) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4f57d2f458923b0d))).get ([c2a5f16f0620079b5, c722dd375a2cae607] : List (PortOrder.Rule (edge c4f57d2f458923b0d))).get 41 20 (by decide) (by decide) (by decide)

theorem s24r6t0 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 6 0) 41 :=
  SingleCatalog.placed _ c4f57d2f458923b0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c5b9fdbbe61b8cb2c) (by decide)

theorem s24r4t1 : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true 4 1) 39 :=
  SingleCatalog.placed _ c8ea6ba05c19b227a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c64e0eaf49654df99) (by decide)

theorem s24proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true r t)
    (29+2*r+2*t+s24cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c7dc30c9306f098aa) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s24cost r t)
  unfold s24cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s24r0t3 R ht
  exact s24tail r t _ (by omega) (by omega) R ht

noncomputable def s24 : SingleCatalog.Site :=
  ⟨"c16-028564943",c7dc30c9306f098aa,6,true,s24cost,0,s24cap,fun r t => by exact @s24proved r t⟩

theorem s61tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s61coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c25aba550ec47c7db)) (p:=9) (edge c3327957577f5c7a5) {0} 3 ⟨s61labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c3327957577f5c7a5) {0} (by exact @cd6ca3a855b3f984c)
    (by omega) (by decide) (fun h => by exact @s61pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c0fae828aff5eee78 : Rule (edge c3e30a50faed50d9f) :=
  labelled_rule c3e30a50faed50d9f c506505ea77394bb5 c66c1f8088f890a49 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c8c617d8b44cc7a71) (by decide) (by decide)

theorem c0bd5fd4fa00a215f : Universal (edge c3e30a50faed50d9f) 24 :=
  ScoreSeed.by_scores ([c9f7628d4e7fc6d6d, c0fae828aff5eee78, cc234d81ddde1e386] : List (Rule (edge c3e30a50faed50d9f))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge c3e30a50faed50d9f) (E:=edge c829443c5f035ec27) (by decide) c104585b8008d3ef6 (by decide))

theorem c3f1346a4af6dcfba : Universal (edge c7826ba73683f30e1) 24 :=
  combine_pieces c7826ba73683f30e1 c3e30a50faed50d9f ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @c0bd5fd4fa00a215f) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c8350b5ae25a6a098 : Rule (edge c784fbbd26d401330) :=
  labelled_rule c784fbbd26d401330 c506505ea77394bb5 c7826ba73683f30e1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3f1346a4af6dcfba) (by decide) (by decide)

theorem c83a94ba5ee45f861 : Universal (edge c784fbbd26d401330) 33 :=
  ScoreSeed.by_scores ([cf35fb1aa06318fe8, c8350b5ae25a6a098, c18fbe7bb42a4d4dc] : List (Rule (edge c784fbbd26d401330))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c784fbbd26d401330) (E:=edge ce4400849230b537a) (by decide) c45ef03d8edbaf7ad (by decide))

theorem s61r2t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c784fbbd26d401330 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c83a94ba5ee45f861) (by decide)

def c8e47841d9ef15e5d : Rule (edge c86684ddf81912ae6) :=
  labelled_rule c86684ddf81912ae6 c506505ea77394bb5 c85478ff9a6de2c15 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cb381c7a0d849c6aa) (by decide) (by decide)

theorem c0829f9b86717fb12 : Universal (edge c86684ddf81912ae6) 26 :=
  by_window ([c8e47841d9ef15e5d, ccd9ba61f572cf432] : List (Rule (edge c86684ddf81912ae6))).get 26 0 13 (by decide) (by decide)

theorem ccef30e56b47c294c : Universal (edge ca5008947b0067f4d) 26 :=
  combine_pieces ca5008947b0067f4d c86684ddf81912ae6 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 4 (by exact @c0829f9b86717fb12) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c474115efcd777b9b : Rule (edge c34d84f6bae16c5c3) :=
  labelled_rule c34d84f6bae16c5c3 c506505ea77394bb5 ca5008947b0067f4d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ccef30e56b47c294c) (by decide) (by decide)

theorem cd04db146abf4cd0c : Universal (edge c34d84f6bae16c5c3) 35 :=
  ScoreSeed.by_scores ([c0880daefc15490a1, c474115efcd777b9b, cf47118cb4adfda9a] : List (Rule (edge c34d84f6bae16c5c3))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c34d84f6bae16c5c3) (E:=edge c82bf7c5afc4cb0f0) (by decide) caa0bfe6749c3bb42 (by decide))

theorem s61r3t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c34d84f6bae16c5c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cd04db146abf4cd0c) (by decide)

theorem ccdf5566c23bc6f21 : Universal (edge c4aa233db3d24cd65) 26 :=
  by_window ([cc02c71e07ea57fde, c9315cbff667d87a5] : List (Rule (edge c4aa233db3d24cd65))).get 26 0 13 (by decide) (by decide)

theorem cf03051ba84f2d076 : Universal (edge cc96d1e2194fc479f) 26 :=
  combine_pieces cc96d1e2194fc479f c4aa233db3d24cd65 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @ccdf5566c23bc6f21) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c888fb0123231dff5 : Rule (edge c970ad9d0ec5ad57c) :=
  labelled_rule c970ad9d0ec5ad57c c506505ea77394bb5 cc96d1e2194fc479f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cf03051ba84f2d076) (by decide) (by decide)

theorem ccda2bf031db7e5d1 : Universal (edge c970ad9d0ec5ad57c) 37 :=
  ScoreSeed.by_scores ([caf6f6fc6e21f9463, c888fb0123231dff5, c8d3671a772b33629] : List (Rule (edge c970ad9d0ec5ad57c))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c970ad9d0ec5ad57c) (E:=edge c6ee203a25eebd495) (by decide) c358b0e5ca0bd9429 (by decide))

theorem s61r4t0 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 4 0) 37 :=
  SingleCatalog.placed _ c970ad9d0ec5ad57c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ccda2bf031db7e5d1) (by decide)

theorem c00cd95e5118c7e7e : Universal (edge c18f68466195f68ba) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c18f68466195f68ba))).get ([ca7fb9f16baf5d68c, c7dc46cf070599c2a, c2939d9f7813d3d76] : List (PortOrder.Rule (edge c18f68466195f68ba))).get 39 19 (by decide) (by decide) (by decide)

theorem s61r4t1 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 4 1) 39 :=
  SingleCatalog.placed _ c18f68466195f68ba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c00cd95e5118c7e7e) (by decide)

theorem s61proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true r t)
    (29+2*r+2*t+s61cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s61cost r t)
  unfold s61cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s61r0t3 R ht
  exact s61tail r t _ (by omega) (by omega) R ht

noncomputable def s61 : SingleCatalog.Site :=
  ⟨"c16-133639098",c25aba550ec47c7db,9,true,s61cost,1,s61cap,fun r t => by exact @s61proved r t⟩

theorem c9ee0ed5681ca9234 : Universal (edge cceaead147171f756) 21 :=
  ScoreSeed.by_scores ([cec2aee06dbfaff1d, cc5bf8c2fefb6d24c] : List (Rule (edge cceaead147171f756))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge cceaead147171f756) (E:=edge cf438b70d6d74118d) (by decide) c66aabfda8c17e306 (by decide))

theorem s63tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s63coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c40d7dbe591b672a4)) (p:=9) (edge cceaead147171f756) {0} 3 ⟨s63labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge cceaead147171f756) {0} (by exact @c9ee0ed5681ca9234)
    (by omega) (by decide) (fun h => by exact @s63pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c299fca0e12082114 : Universal (edge ceb8fd2e529de253a) 12 :=
  combine_pieces ceb8fd2e529de253a c5aaf4f324b801cc7 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @cd9359de3d78e822c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce94e8ee754655d1f : Rule (edge cf0b68d36a94e39b8) :=
  labelled_rule cf0b68d36a94e39b8 c506505ea77394bb5 ceb8fd2e529de253a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c299fca0e12082114) (by decide) (by decide)

theorem cf582a5fda1dbf984 : Universal (edge cf0b68d36a94e39b8) 20 :=
  ScoreSeed.by_scores ([cea5e61cb1be869d9, ce94e8ee754655d1f, ce13e785911b09c61] : List (Rule (edge cf0b68d36a94e39b8))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge cf0b68d36a94e39b8) (E:=edge c3e3b19e489a7cd9f) (by decide) c65a06a91f0f93586 (by decide))

theorem c911161f6f81ea317 : Universal (edge ca10aa445d75e1daa) 20 :=
  combine_pieces ca10aa445d75e1daa cf0b68d36a94e39b8 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @cf582a5fda1dbf984) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def ce09153c522c6cf03 : Rule (edge c40d7dbe591b672a4) :=
  labelled_rule c40d7dbe591b672a4 c506505ea77394bb5 ca10aa445d75e1daa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c911161f6f81ea317) (by decide) (by decide)

theorem cbe6b1ec92caef21d : Universal (edge c40d7dbe591b672a4) 29 :=
  ScoreSeed.by_scores ([ca48442d307d6453a, ce09153c522c6cf03] : List (Rule (edge c40d7dbe591b672a4))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c40d7dbe591b672a4) (E:=edge c8012e6e40001c2fe) (by decide) c391239b8e1da72d0 (by decide))

theorem s63r0t0 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c40d7dbe591b672a4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cbe6b1ec92caef21d) (by decide)

theorem c15ecbe544a67c6f3 : Universal (edge cfa6b6327eaefdb07) 22 :=
  combine_pieces cfa6b6327eaefdb07 c6e2dc833c15756e2 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @c5785fa2fdf37875c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def ccf4a568997ec4f12 : Rule (edge c3d76af0b1828f164) :=
  labelled_rule c3d76af0b1828f164 c506505ea77394bb5 cfa6b6327eaefdb07 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c15ecbe544a67c6f3) (by decide) (by decide)

def c758e2d338883710c : Rule (edge c3d76af0b1828f164) :=
  labelled_rule c3d76af0b1828f164 c4038fb9b25c265fd cceaead147171f756 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 21 (by exact @cc08c759421f57f75) (by exact @c9ee0ed5681ca9234) (by decide) (by decide)

theorem cbe8cb22d8ff1aee9 : Universal (edge c3d76af0b1828f164) 31 :=
  ScoreSeed.by_scores ([c3e63251d57926b1b, ccf4a568997ec4f12, c758e2d338883710c] : List (Rule (edge c3d76af0b1828f164))).get 31 14 20 (by decide) (PortOrder.turn_middle (D:=edge c3d76af0b1828f164) (E:=edge c3bbe3aab7441f996) (by decide) c6c85baeba6d62ba1 (by decide))

theorem s63r1t0 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c3d76af0b1828f164 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cbe8cb22d8ff1aee9) (by decide)

def c7818695a76740aea : Rule (edge c531fbf48ed767c55) :=
  labelled_rule c531fbf48ed767c55 c506505ea77394bb5 cedd8188756e990b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ca27f08df2f0eea2c) (by decide) (by decide)

theorem cae4c7177e54db216 : Universal (edge c531fbf48ed767c55) 22 :=
  by_window ([c7818695a76740aea, cd8534e83cf93d444] : List (Rule (edge c531fbf48ed767c55))).get 22 0 11 (by decide) (by decide)

theorem ca3f88f175b68c2c2 : Universal (edge c4ca9f7352e3b24d0) 22 :=
  combine_pieces c4ca9f7352e3b24d0 c531fbf48ed767c55 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @cae4c7177e54db216) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb0ace5198d1871e5 : Rule (edge cd0a89d80e636aa8a) :=
  labelled_rule cd0a89d80e636aa8a c506505ea77394bb5 c4ca9f7352e3b24d0 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca3f88f175b68c2c2) (by decide) (by decide)

def ccc0daff750f545bb : Rule (edge cd0a89d80e636aa8a) :=
  labelled_rule cd0a89d80e636aa8a c23c160a343dda29e cceaead147171f756 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 21 (by exact @c3eac7d81e22cfc6b) (by exact @c9ee0ed5681ca9234) (by decide) (by decide)

theorem c4e9f77f5f3e33c3e : Universal (edge cd0a89d80e636aa8a) 33 :=
  ScoreSeed.by_scores ([cffee3ccb69ba38cc, cb0ace5198d1871e5, ccc0daff750f545bb] : List (Rule (edge cd0a89d80e636aa8a))).get 33 15 20 (by decide) (PortOrder.turn_middle (D:=edge cd0a89d80e636aa8a) (E:=edge c91fabdf1e646cdb2) (by decide) cb06be3cc965bab52 (by decide))

theorem s63r2t0 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 2 0) 33 :=
  SingleCatalog.placed _ cd0a89d80e636aa8a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4e9f77f5f3e33c3e) (by decide)

def c89df1c3f691c3e3e : Rule (edge c13842e9d18859f7e) :=
  labelled_rule c13842e9d18859f7e c506505ea77394bb5 c7cb0d60c6a4a5f58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7125a2c44a84516c) (by decide) (by decide)

theorem c19cdbee96ff0a2d5 : Universal (edge c13842e9d18859f7e) 23 :=
  by_window ([c89df1c3f691c3e3e, c83fafd6a73169468] : List (Rule (edge c13842e9d18859f7e))).get 23 0 11 (by decide) (by decide)

theorem cb9871067b40a86cc : Universal (edge cfa67ce48b91a3e3e) 23 :=
  combine_pieces cfa67ce48b91a3e3e c13842e9d18859f7e ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @c19cdbee96ff0a2d5) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c14251708b573daad : Rule (edge c5e17c2195b933252) :=
  labelled_rule c5e17c2195b933252 c506505ea77394bb5 cfa67ce48b91a3e3e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cb9871067b40a86cc) (by decide) (by decide)

def c4626cee78449738b : Rule (edge c5e17c2195b933252) :=
  labelled_rule c5e17c2195b933252 c610b7f39ce6e06a1 cceaead147171f756 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 21 (by exact @c3ce7e2d578d5b7e1) (by exact @c9ee0ed5681ca9234) (by decide) (by decide)

theorem c6f0b82d66ed2dde2 : Universal (edge c5e17c2195b933252) 35 :=
  ScoreSeed.by_scores ([c3f842a2e8a3c7b84, c14251708b573daad, c4626cee78449738b] : List (Rule (edge c5e17c2195b933252))).get 35 16 20 (by decide) (PortOrder.turn_middle (D:=edge c5e17c2195b933252) (E:=edge c5157856d6d31fa6a) (by decide) cbd7c6333f36ba3a3 (by decide))

theorem s63r3t0 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c5e17c2195b933252 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c6f0b82d66ed2dde2) (by decide)

theorem c41cb3c7b2003dbe8 : Universal (edge c8d3c7b1d81b96fae) 26 :=
  by_window ([cff521d8a1c32f720, c8e982bfe7392b0ef] : List (Rule (edge c8d3c7b1d81b96fae))).get 26 0 11 (by decide) (by decide)

theorem ce3473349afc63b4a : Universal (edge c0ab6ba8ef6a02815) 26 :=
  combine_pieces c0ab6ba8ef6a02815 c8d3c7b1d81b96fae ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @c41cb3c7b2003dbe8) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cf8466e7cfa857d24 : Rule (edge cd5e4aae4e4a8fd1c) :=
  labelled_rule cd5e4aae4e4a8fd1c c506505ea77394bb5 c0ab6ba8ef6a02815 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ce3473349afc63b4a) (by decide) (by decide)

def c06ca476e03402303 : Rule (edge cd5e4aae4e4a8fd1c) :=
  labelled_rule cd5e4aae4e4a8fd1c c8fc51f7eb37c7936 cceaead147171f756 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 21 (by exact @c9a42a21c55c730d0) (by exact @c9ee0ed5681ca9234) (by decide) (by decide)

theorem ca2ed4194b63c0c9b : Universal (edge cd5e4aae4e4a8fd1c) 37 :=
  ScoreSeed.by_scores ([c1eb20786c46b717a, cf8466e7cfa857d24, c06ca476e03402303] : List (Rule (edge cd5e4aae4e4a8fd1c))).get 37 17 20 (by decide) (PortOrder.turn_middle (D:=edge cd5e4aae4e4a8fd1c) (E:=edge c16bceedfd61d1d0d) (by decide) c198199c3671d8f84 (by decide))

theorem s63r4t0 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 4 0) 37 :=
  SingleCatalog.placed _ cd5e4aae4e4a8fd1c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca2ed4194b63c0c9b) (by decide)

theorem s63proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true r t)
    (29+2*r+2*t+s63cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s63cost r t)
  unfold s63cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s63r1t2 R ht
  exact s63tail r t _ (by omega) (by omega) R ht

noncomputable def s63 : SingleCatalog.Site :=
  ⟨"c16-133639110",c40d7dbe591b672a4,9,true,s63cost,1,s63cap,fun r t => by exact @s63proved r t⟩

theorem c7de0ebd49174d759 : Universal (edge c625e8cfaee36c67e) 21 :=
  ScoreSeed.by_scores ([c74b31367b535e948, cd4d7bdf3236b677f, cabb2980d3feb74a7] : List (Rule (edge c625e8cfaee36c67e))).get 21 9 10 (by decide) ca830a34b29412389

theorem s65tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s65coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cc5ed544616ec76d3)) (p:=9) (edge c625e8cfaee36c67e) {0} 3 ⟨s65labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c625e8cfaee36c67e) {0} (by exact @c7de0ebd49174d759)
    (by omega) (by decide) (fun h => by exact @s65pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c5720cd0ffa433b1b : Rule (edge c6809d98803a61dc5) :=
  labelled_rule c6809d98803a61dc5 c506505ea77394bb5 c5aaf4f324b801cc7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cd9359de3d78e822c) (by decide) (by decide)

theorem cfebbe48e0a8a2458 : Universal (edge c6809d98803a61dc5) 16 :=
  by_window ([c80c0630527749062, c5720cd0ffa433b1b] : List (Rule (edge c6809d98803a61dc5))).get 16 0 8 (by decide) (by decide)

theorem cc6449b1d4b1ac62a : Universal (edge c2e513f6f18bc9aba) 16 :=
  combine_pieces c2e513f6f18bc9aba c6809d98803a61dc5 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @cfebbe48e0a8a2458) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c52f748269ee7808d : Rule (edge c1e055d53d2b30aed) :=
  labelled_rule c1e055d53d2b30aed c506505ea77394bb5 c2e513f6f18bc9aba ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cc6449b1d4b1ac62a) (by decide) (by decide)

theorem cacdbc540e5ada5aa : Universal (edge c1e055d53d2b30aed) 22 :=
  ScoreSeed.by_scores ([c7e2291c6d73a5743, c7f281bbb7db4a188, c52f748269ee7808d] : List (Rule (edge c1e055d53d2b30aed))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge c1e055d53d2b30aed) (E:=edge cef04f940ef508a86) (by decide) c75dc390fb13c2111 (by decide))

theorem c85c94da0645e6ad5 : Universal (edge c6159eb3dbb252f35) 22 :=
  combine_pieces c6159eb3dbb252f35 c1e055d53d2b30aed c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @cacdbc540e5ada5aa) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c6a9808d84a598d1a : Rule (edge cc5ed544616ec76d3) :=
  labelled_rule cc5ed544616ec76d3 c506505ea77394bb5 c6159eb3dbb252f35 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c85c94da0645e6ad5) (by decide) (by decide)

def c964597219e512c41 : Rule (edge cc5ed544616ec76d3) :=
  labelled_rule cc5ed544616ec76d3 c6908af8c87dfe9b6 cf0b68d36a94e39b8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @cf582a5fda1dbf984) (by decide) (by decide)

theorem cfed7883d22083f69 : Universal (edge cc5ed544616ec76d3) 29 :=
  ScoreSeed.by_scores ([c4b7dd7b283e55f03, c6a9808d84a598d1a, c964597219e512c41] : List (Rule (edge cc5ed544616ec76d3))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge cc5ed544616ec76d3) (E:=edge cffd6493fe8f03b74) (by decide) c92fac98e1edabab0 (by decide))

theorem s65r0t0 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 0 0) 29 :=
  SingleCatalog.placed _ cc5ed544616ec76d3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cfed7883d22083f69) (by decide)

theorem c35b978dbe3f906f7 : Universal (edge cf99f34b22f935c40) 24 :=
  combine_pieces cf99f34b22f935c40 c621e0f21f47ff3e0 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c74d3d9f2f4623cec) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c8f683b8555a4332a : Rule (edge c3dad73b2ea875cc4) :=
  labelled_rule c3dad73b2ea875cc4 c506505ea77394bb5 cf99f34b22f935c40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c35b978dbe3f906f7) (by decide) (by decide)

def c3ddb7bcba8b2c36c : Rule (edge c3dad73b2ea875cc4) :=
  labelled_rule c3dad73b2ea875cc4 c4038fb9b25c265fd c625e8cfaee36c67e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 21 (by exact @cc08c759421f57f75) (by exact @c7de0ebd49174d759) (by decide) (by decide)

theorem c65e306347b2d8762 : Universal (edge c3dad73b2ea875cc4) 31 :=
  ScoreSeed.by_scores ([c4e563458497c943e, c8f683b8555a4332a, c3ddb7bcba8b2c36c] : List (Rule (edge c3dad73b2ea875cc4))).get 31 14 20 (by decide) (PortOrder.turn_middle (D:=edge c3dad73b2ea875cc4) (E:=edge c359999a072c16c24) (by decide) ca62714a00c413958 (by decide))

theorem s65r1t0 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c3dad73b2ea875cc4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c65e306347b2d8762) (by decide)

def c6b1ebdfd96058932 : Rule (edge c985ae1268ab9248e) :=
  labelled_rule c985ae1268ab9248e c506505ea77394bb5 cd4799f53d1d2ced0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cf6409f852b0aabeb) (by decide) (by decide)

theorem ce893b088292d71a1 : Universal (edge c985ae1268ab9248e) 24 :=
  by_window ([c1ae09d61a50ccc6a, c6b1ebdfd96058932] : List (Rule (edge c985ae1268ab9248e))).get 24 0 12 (by decide) (by decide)

theorem ce8df134be4dc2fa4 : Universal (edge c2f2ba05174534bc0) 24 :=
  combine_pieces c2f2ba05174534bc0 c985ae1268ab9248e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @ce893b088292d71a1) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c6eb6e13ff4f9fc63 : Rule (edge c6811f869cf61b4a4) :=
  labelled_rule c6811f869cf61b4a4 c506505ea77394bb5 c2f2ba05174534bc0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ce8df134be4dc2fa4) (by decide) (by decide)

def c6176a7537f594c4d : Rule (edge c6811f869cf61b4a4) :=
  labelled_rule c6811f869cf61b4a4 c23c160a343dda29e c625e8cfaee36c67e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 21 (by exact @c3eac7d81e22cfc6b) (by exact @c7de0ebd49174d759) (by decide) (by decide)

theorem c27d26392bd624085 : Universal (edge c6811f869cf61b4a4) 33 :=
  ScoreSeed.by_scores ([c243fff38bf0f074b, c6eb6e13ff4f9fc63, c6176a7537f594c4d] : List (Rule (edge c6811f869cf61b4a4))).get 33 15 20 (by decide) (PortOrder.turn_middle (D:=edge c6811f869cf61b4a4) (E:=edge c2900d0e6ca7241d7) (by decide) cf8d03c97697a87d9 (by decide))

theorem s65r2t0 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c6811f869cf61b4a4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c27d26392bd624085) (by decide)

theorem cd57a1f4efa8973e8 : Universal (edge c7d61fc76db51fe88) 24 :=
  by_window ([cb577b8157239351e, cca681d4d8b451797, c0ec60dc8359f196f] : List (Rule (edge c7d61fc76db51fe88))).get 24 0 12 (by decide) (by decide)

theorem c3bcbdd97acd0560f : Universal (edge c42cf2b2a52454a20) 24 :=
  combine_pieces c42cf2b2a52454a20 c7d61fc76db51fe88 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @cd57a1f4efa8973e8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c38cdb7bb715e945f : Rule (edge c85acf0e5e55397cc) :=
  labelled_rule c85acf0e5e55397cc c506505ea77394bb5 c42cf2b2a52454a20 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3bcbdd97acd0560f) (by decide) (by decide)

def c515d69404493f41f : Rule (edge c85acf0e5e55397cc) :=
  labelled_rule c85acf0e5e55397cc c610b7f39ce6e06a1 c625e8cfaee36c67e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 21 (by exact @c3ce7e2d578d5b7e1) (by exact @c7de0ebd49174d759) (by decide) (by decide)

theorem c50db7da773563c1a : Universal (edge c85acf0e5e55397cc) 35 :=
  ScoreSeed.by_scores ([c4423589123ada8c4, c38cdb7bb715e945f, c515d69404493f41f] : List (Rule (edge c85acf0e5e55397cc))).get 35 16 20 (by decide) (PortOrder.turn_middle (D:=edge c85acf0e5e55397cc) (E:=edge c861feedc0a373afa) (by decide) ce8ed8ec96a315784 (by decide))

theorem s65r3t0 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c85acf0e5e55397cc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c50db7da773563c1a) (by decide)

theorem s65r4t0 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 4 0) 38 :=
  SingleCatalog.placed _ c534d56bb2cc83ab0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce19d55d9a74ecf07) (by decide)

theorem c36d3c93210737f82 : Universal (edge cd88bcbee2f93c75f) 14 :=
  by_window ([c1c24e5e204372a0c, c9b3b6cbdd8c57184, cce936aa8d9818a3a] : List (Rule (edge cd88bcbee2f93c75f))).get 14 0 6 (by decide) (by decide)

def c22b84d6915c3e961 : Rule (edge c1779cf2add7a2420) :=
  labelled_rule c1779cf2add7a2420 c506505ea77394bb5 cd88bcbee2f93c75f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c36d3c93210737f82) (by decide) (by decide)

theorem c0d1f67d50b2c0daf : Universal (edge c1779cf2add7a2420) 16 :=
  by_window ([c08849db57d747eb1, c22b84d6915c3e961, c4768af4222d703eb] : List (Rule (edge c1779cf2add7a2420))).get 16 0 8 (by decide) (by decide)

theorem c8e1edfec90479308 : Universal (edge c9fe93fc781e4a14f) 16 :=
  combine_pieces c9fe93fc781e4a14f c1779cf2add7a2420 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @c0d1f67d50b2c0daf) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c85ebd2e515e6d36c : Rule (edge c7d88a1d1f949316c) :=
  labelled_rule c7d88a1d1f949316c c506505ea77394bb5 c9fe93fc781e4a14f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c8e1edfec90479308) (by decide) (by decide)

theorem c5bebb692ac16c009 : Universal (edge c7d88a1d1f949316c) 22 :=
  ScoreSeed.by_scores ([c31d6c96f9a5f4e4e, ce221c1ef5968b921, c85ebd2e515e6d36c] : List (Rule (edge c7d88a1d1f949316c))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge c7d88a1d1f949316c) (E:=edge ccfe7126c50f6cdc7) (by decide) c00a508c234aa40ee (by decide))

theorem ce837c0369ada3189 : Universal (edge cdc75977e85699e2e) 22 :=
  combine_pieces cdc75977e85699e2e c7d88a1d1f949316c c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 2 (by exact @c5bebb692ac16c009) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c74290958698051e2 : Rule (edge c1b8960647ebf9d3c) :=
  labelled_rule c1b8960647ebf9d3c c506505ea77394bb5 cdc75977e85699e2e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce837c0369ada3189) (by decide) (by decide)

theorem c38a8733eccc0860a : Universal (edge cb4e38d5d7afcbf66) 14 :=
  combine_pieces cb4e38d5d7afcbf66 cd88bcbee2f93c75f c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @c36d3c93210737f82) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1fd47925da2b5865 : Rule (edge c927c0065326ba95a) :=
  labelled_rule c927c0065326ba95a c506505ea77394bb5 cb4e38d5d7afcbf66 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c38a8733eccc0860a) (by decide) (by decide)

theorem c94c540ce05d6c0b6 : Universal (edge c927c0065326ba95a) 20 :=
  ScoreSeed.by_scores ([cd5b88a5bbc89e8cd, c1fd47925da2b5865, ca365938f424eef66] : List (Rule (edge c927c0065326ba95a))).get 20 7 10 (by decide) (PortOrder.turn_middle (D:=edge c927c0065326ba95a) (E:=edge c1df1d61625bfd064) (by decide) c31f6c24f528256a5 (by decide))

def c2ec7a757aafea60b : Rule (edge c1b8960647ebf9d3c) :=
  labelled_rule c1b8960647ebf9d3c c6908af8c87dfe9b6 c927c0065326ba95a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c94c540ce05d6c0b6) (by decide) (by decide)

theorem c9135a97f08dbfe72 : Universal (edge c1b8960647ebf9d3c) 31 :=
  ScoreSeed.by_scores ([caf2d34225c05ab0b, c74290958698051e2, c2ec7a757aafea60b] : List (Rule (edge c1b8960647ebf9d3c))).get 31 14 19 (by decide) c36222b22cf8f0ec8

theorem s65r0t1 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c1b8960647ebf9d3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9135a97f08dbfe72) (by decide)

def cf22e844499c7d5d5 : Rule (edge ce23b31bdc404c2ee) :=
  labelled_rule ce23b31bdc404c2ee c506505ea77394bb5 cca2ae9f6c98422b0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cb2523dc7e29783c9) (by decide) (by decide)

theorem c1dc98456552971cc : Universal (edge ce23b31bdc404c2ee) 24 :=
  by_window ([ca357bbe25dbe0a61, cf22e844499c7d5d5] : List (Rule (edge ce23b31bdc404c2ee))).get 24 0 12 (by decide) (by decide)

theorem cc2e05a21a1ce0fec : Universal (edge ce5275d0582830c7d) 24 :=
  combine_pieces ce5275d0582830c7d ce23b31bdc404c2ee c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @c1dc98456552971cc) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c43464413da7740a0 : Rule (edge cabd6a5deeffa83ba) :=
  labelled_rule cabd6a5deeffa83ba c506505ea77394bb5 ce5275d0582830c7d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cc2e05a21a1ce0fec) (by decide) (by decide)

theorem c2e1414e4a0000db2 : Universal (edge cd2cca7c7b3edbda1) 21 :=
  combine_pieces cd2cca7c7b3edbda1 c625e8cfaee36c67e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @c7de0ebd49174d759) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c5fd4dfac8a8fe4f6 : Rule (edge cabd6a5deeffa83ba) :=
  labelled_rule cabd6a5deeffa83ba c4038fb9b25c265fd cd2cca7c7b3edbda1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 21 (by exact @cc08c759421f57f75) (by exact @c2e1414e4a0000db2) (by decide) (by decide)

theorem cecc46300601401f7 : Universal (edge cabd6a5deeffa83ba) 33 :=
  ScoreSeed.by_scores ([ceca333f25ac29840, c43464413da7740a0, c5fd4dfac8a8fe4f6] : List (Rule (edge cabd6a5deeffa83ba))).get 33 15 20 (by decide) c03818b8e5dedb54e

theorem s65r1t1 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 1 1) 33 :=
  SingleCatalog.placed _ cabd6a5deeffa83ba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cecc46300601401f7) (by decide)

theorem cefa1bc3cec7e9f94 : Universal (edge ca59226d7a6dae0a6) 24 :=
  by_window ([c784ff8b30263a22f, cd755da6bc9691131, c92d0406f9cee91df] : List (Rule (edge ca59226d7a6dae0a6))).get 24 0 12 (by decide) (by decide)

theorem c643e1bfa33670cfd : Universal (edge cbbaf4d6e515dbf5d) 24 :=
  combine_pieces cbbaf4d6e515dbf5d ca59226d7a6dae0a6 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @cefa1bc3cec7e9f94) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c75c7812fea72c94a : Rule (edge c53ae8c6b386c16cd) :=
  labelled_rule c53ae8c6b386c16cd c506505ea77394bb5 cbbaf4d6e515dbf5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c643e1bfa33670cfd) (by decide) (by decide)

def c307a9c4dc1d843f4 : Rule (edge c53ae8c6b386c16cd) :=
  labelled_rule c53ae8c6b386c16cd c23c160a343dda29e cd2cca7c7b3edbda1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 21 (by exact @c3eac7d81e22cfc6b) (by exact @c2e1414e4a0000db2) (by decide) (by decide)

theorem ce174bfd1c482f232 : Universal (edge c53ae8c6b386c16cd) 35 :=
  ScoreSeed.by_scores ([cede9b528c9b3f750, c75c7812fea72c94a, c307a9c4dc1d843f4] : List (Rule (edge c53ae8c6b386c16cd))).get 35 16 20 (by decide) c96840934b6683a9f

theorem s65r2t1 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c53ae8c6b386c16cd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce174bfd1c482f232) (by decide)

def c4e98e1676411a020 : Rule (edge c954773d68d0ad53f) :=
  labelled_rule c954773d68d0ad53f c333a878e83ea8d96 ced10fce7b9c02fbb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cc2dd29a6802307d8) (by decide) (by decide)

def c2330a1042624dfe9 : Rule (edge caf613700b0898579) :=
  labelled_rule caf613700b0898579 c506505ea77394bb5 c4428b0f6eb45d3e1 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c5ce721606338da1f) (by decide) (by decide)

theorem c8987be95372a4a7c : Universal (edge caf613700b0898579) 18 :=
  by_window ([cc31111b9ea7795d0, c2330a1042624dfe9, c31acd4f0ea16bf8c] : List (Rule (edge caf613700b0898579))).get 18 0 8 (by decide) (by decide)

theorem c280f25119a4b3c41 : Universal (edge c032096c631aca977) 18 :=
  combine_pieces c032096c631aca977 caf613700b0898579 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c8987be95372a4a7c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce83bd7be3d3c3f9c : Rule (edge c954773d68d0ad53f) :=
  labelled_rule c954773d68d0ad53f c506505ea77394bb5 c032096c631aca977 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c280f25119a4b3c41) (by decide) (by decide)

theorem cc908a7f5a432969a : Universal (edge c954773d68d0ad53f) 22 :=
  ScoreSeed.by_scores ([c5e559639fde11576, c4e98e1676411a020, ce83bd7be3d3c3f9c] : List (Rule (edge c954773d68d0ad53f))).get 22 8 11 (by decide) (PortOrder.turn_middle (D:=edge c954773d68d0ad53f) (E:=edge ccf7ae0d06ddd30a4) (by decide) c2f09a7448301a85e (by decide))

theorem c49a292560f81da3b : Universal (edge c01f6d969a3510fa3) 22 :=
  combine_pieces c01f6d969a3510fa3 c954773d68d0ad53f c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 2 (by exact @cc908a7f5a432969a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cebc2e5c3e5b22a73 : Rule (edge c384e2abd668bb51a) :=
  labelled_rule c384e2abd668bb51a c506505ea77394bb5 c01f6d969a3510fa3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c49a292560f81da3b) (by decide) (by decide)

theorem cbdc6fb4fa9d3d3e7 : Universal (edge c384e2abd668bb51a) 33 :=
  PortOrder.by_crossing ([cebc2e5c3e5b22a73] : List (Rule (edge c384e2abd668bb51a))).get ([c037f4e618888f77d, c7a9b8c1243db6162] : List (PortOrder.Rule (edge c384e2abd668bb51a))).get 33 16 (by decide) (by decide) (by decide)

theorem s65r0t2 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c384e2abd668bb51a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cbdc6fb4fa9d3d3e7) (by decide)

def c476fd5f672768238 : Rule (edge c59ca062189a23992) :=
  labelled_rule c59ca062189a23992 c4038fb9b25c265fd ced10fce7b9c02fbb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @cc2dd29a6802307d8) (by decide) (by decide)

def ce6d10a71cb6ec4e8 : Rule (edge c59ca062189a23992) :=
  labelled_rule c59ca062189a23992 c506505ea77394bb5 c91e3d9979e00db3f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf734b453addadcc2) (by decide) (by decide)

theorem ca56a7c9396e20944 : Universal (edge c59ca062189a23992) 24 :=
  by_window ([c476fd5f672768238, ce6d10a71cb6ec4e8] : List (Rule (edge c59ca062189a23992))).get 24 0 12 (by decide) (by decide)

theorem cef8984935f111b5d : Universal (edge cac55c09813188b2d) 24 :=
  combine_pieces cac55c09813188b2d c59ca062189a23992 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @ca56a7c9396e20944) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cef8c8beb1162c714 : Rule (edge c72611dad44f4ea13) :=
  labelled_rule c72611dad44f4ea13 c506505ea77394bb5 cac55c09813188b2d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cef8984935f111b5d) (by decide) (by decide)

theorem cfd09556ee1c8dbff : Universal (edge c72611dad44f4ea13) 35 :=
  PortOrder.by_crossing ([cef8c8beb1162c714] : List (Rule (edge c72611dad44f4ea13))).get ([cbd83f33c5cdfb840, cca0f75810b7190fb] : List (PortOrder.Rule (edge c72611dad44f4ea13))).get 35 17 (by decide) (by decide) (by decide)

theorem s65r1t2 : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c72611dad44f4ea13 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cfd09556ee1c8dbff) (by decide)

theorem s65proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true r t)
    (29+2*r+2*t+s65cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cc5ed544616ec76d3) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s65cost r t)
  unfold s65cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s65r1t2 R ht
  exact s65tail r t _ (by omega) (by omega) R ht

noncomputable def s65 : SingleCatalog.Site :=
  ⟨"c16-133639146",cc5ed544616ec76d3,9,true,s65cost,1,s65cap,fun r t => by exact @s65proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x06
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x03
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x05
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x03
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c9079f997192a8f3e : Universal (edge ce698bd8a80ca3a8e) 20 :=
  ScoreSeed.by_scores ([c5d6bb312eead0e3a, ca4b1a56814cadcd0, c8fc109c82c19cd78] : List (Rule (edge ce698bd8a80ca3a8e))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge ce698bd8a80ca3a8e) (E:=edge cc0f6baaa13ea93f6) (by decide) cda7f86eaba0533a1 (by decide))

theorem s26tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s26coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c457b5b1d416396f5)) (p:=2) (edge ce698bd8a80ca3a8e) {1} 3 ⟨s26labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge ce698bd8a80ca3a8e) {1} (by exact @c9079f997192a8f3e)
    (by omega) (by decide) (fun h => by exact @s26pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c4a482a9278e05fe0 : Universal (edge c095e2afc4142ef47) 16 :=
  combine_pieces c095e2afc4142ef47 c00b1a30da68c93f8 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1]).get
    16 2 (by exact @ceee6868957c884e6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7dfe362e2a84549e : Rule (edge cca416bd213ba979a) :=
  labelled_rule cca416bd213ba979a c506505ea77394bb5 c095e2afc4142ef47 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c4a482a9278e05fe0) (by decide) (by decide)

theorem caeadf319ff7ffea4 : Universal (edge cca416bd213ba979a) 22 :=
  ScoreSeed.by_scores ([cb2dff399d6ba310e, c7dfe362e2a84549e, cee1a89ca2edbff85] : List (Rule (edge cca416bd213ba979a))).get 22 8 13 (by decide) (PortOrder.turn_middle (D:=edge cca416bd213ba979a) (E:=edge cf8efd7f2279704ca) (by decide) cbe1427f18a821380 (by decide))

theorem c71d6947d8886c287 : Universal (edge cf81b78ca97ac22a3) 22 :=
  combine_pieces cf81b78ca97ac22a3 cca416bd213ba979a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @caeadf319ff7ffea4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cf5758912ddc7e845 : Rule (edge c457b5b1d416396f5) :=
  labelled_rule c457b5b1d416396f5 c506505ea77394bb5 cf81b78ca97ac22a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c71d6947d8886c287) (by decide) (by decide)

theorem c4eb29617b8f1976e : Universal (edge c457b5b1d416396f5) 29 :=
  ScoreSeed.by_scores ([cfdd63760e46eeaf1, cf5758912ddc7e845, c295143288947de40] : List (Rule (edge c457b5b1d416396f5))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c457b5b1d416396f5) (E:=edge c34d5fa2fdbf2a8d9) (by decide) c9b24b789accf7d3e (by decide))

theorem s26r0t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 0 0) 29 :=
  SingleCatalog.placed _ c457b5b1d416396f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4eb29617b8f1976e) (by decide)

def c16fb0e9d8d668b79 : Rule (edge c000877a4869e6c61) :=
  labelled_rule c000877a4869e6c61 c4038fb9b25c265fd ce698bd8a80ca3a8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c9079f997192a8f3e) (by decide) (by decide)

theorem cee464e8ad49610a9 : Universal (edge ce3a26b84edc1e5bc) 24 :=
  combine_pieces ce3a26b84edc1e5bc c3ba6c7ed883c8228 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c024b9da1a99a815b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca6b85fde0412d8dd : Rule (edge c000877a4869e6c61) :=
  labelled_rule c000877a4869e6c61 c506505ea77394bb5 ce3a26b84edc1e5bc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cee464e8ad49610a9) (by decide) (by decide)

theorem c9d975a01dd0a3443 : Universal (edge c000877a4869e6c61) 31 :=
  ScoreSeed.by_scores ([c585f2b54a908910e, c16fb0e9d8d668b79, ca6b85fde0412d8dd] : List (Rule (edge c000877a4869e6c61))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c000877a4869e6c61) (E:=edge c33c399ee627bdb88) (by decide) c3b843469a5e9a1b6 (by decide))

theorem s26r1t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 1 0) 31 :=
  SingleCatalog.placed _ c000877a4869e6c61 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c9d975a01dd0a3443) (by decide)

def c7183f06d1b63d2e6 : Rule (edge c28c2064db02515b8) :=
  labelled_rule c28c2064db02515b8 c23c160a343dda29e ce698bd8a80ca3a8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c9079f997192a8f3e) (by decide) (by decide)

def c00505a56a9f709ad : Rule (edge cc03f0b320da8b8fe) :=
  labelled_rule cc03f0b320da8b8fe c506505ea77394bb5 cfba7c165952a9ff2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ce08406c94904d30d) (by decide) (by decide)

theorem cc20c5d47f3a72b6e : Universal (edge cc03f0b320da8b8fe) 26 :=
  ScoreSeed.by_scores ([c1401bab78559ce1e, c00505a56a9f709ad, c33852e0173664251] : List (Rule (edge cc03f0b320da8b8fe))).get 26 10 13 (by decide) (PortOrder.turn_middle (D:=edge cc03f0b320da8b8fe) (E:=edge c9a9354814c6d00bb) (by decide) c6b3679feede5bcb4 (by decide))

theorem c3da72f4e3fcc5323 : Universal (edge c8f3554a26e15a432) 26 :=
  combine_pieces c8f3554a26e15a432 cc03f0b320da8b8fe c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @cc20c5d47f3a72b6e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c899104a4daf9aa57 : Rule (edge c28c2064db02515b8) :=
  labelled_rule c28c2064db02515b8 c506505ea77394bb5 c8f3554a26e15a432 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c3da72f4e3fcc5323) (by decide) (by decide)

theorem c0ca0ab3012ea320b : Universal (edge c28c2064db02515b8) 33 :=
  ScoreSeed.by_scores ([cbf8141982cca77e0, c7183f06d1b63d2e6, c899104a4daf9aa57] : List (Rule (edge c28c2064db02515b8))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c28c2064db02515b8) (E:=edge cffcf075fe9f1d7ca) (by decide) cafafe59bd9034fe1 (by decide))

theorem s26r2t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 2 0) 33 :=
  SingleCatalog.placed _ c28c2064db02515b8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c0ca0ab3012ea320b) (by decide)

def c35e05994228e8428 : Rule (edge c8fc2311e27f86c63) :=
  labelled_rule c8fc2311e27f86c63 c610b7f39ce6e06a1 ce698bd8a80ca3a8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c9079f997192a8f3e) (by decide) (by decide)

def c8af71662c2f674d4 : Rule (edge c07763c8a8beba289) :=
  labelled_rule c07763c8a8beba289 c506505ea77394bb5 c29edf5805f5a8d53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ceab8db0cf7ffa16f) (by decide) (by decide)

theorem cefaf5f9da76e05c2 : Universal (edge c07763c8a8beba289) 28 :=
  by_window ([ca596bcac791b98ad, c8af71662c2f674d4] : List (Rule (edge c07763c8a8beba289))).get 28 0 14 (by decide) (by decide)

theorem ce273417ad4dc39b2 : Universal (edge c1447071523bbb657) 28 :=
  combine_pieces c1447071523bbb657 c07763c8a8beba289 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @cefaf5f9da76e05c2) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca831de35e2d3e464 : Rule (edge c8fc2311e27f86c63) :=
  labelled_rule c8fc2311e27f86c63 c506505ea77394bb5 c1447071523bbb657 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @ce273417ad4dc39b2) (by decide) (by decide)

theorem c15386b1c3cd50a0e : Universal (edge c8fc2311e27f86c63) 35 :=
  ScoreSeed.by_scores ([c87801363fa0d5c39, c35e05994228e8428, ca831de35e2d3e464] : List (Rule (edge c8fc2311e27f86c63))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge c8fc2311e27f86c63) (E:=edge c237a5695076f5ccc) (by decide) c7fa9f2914c26da5f (by decide))

theorem s26r3t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 3 0) 35 :=
  SingleCatalog.placed _ c8fc2311e27f86c63 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c15386b1c3cd50a0e) (by decide)

theorem cdb9c8a100f266535 : Universal (edge cb4a6a6d461f7d7df) 20 :=
  combine_pieces cb4a6a6d461f7d7df ce698bd8a80ca3a8e c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c9079f997192a8f3e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cfeba40afa45a0339 : Rule (edge c7058391c35b9409f) :=
  labelled_rule c7058391c35b9409f c333a878e83ea8d96 cb4a6a6d461f7d7df ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @cdb9c8a100f266535) (by decide) (by decide)

theorem c2d41bf634892cbff : Universal (edge c7791b74b14434f96) 21 :=
  ScoreSeed.by_scores ([c59f5c2b2ec7b8c52, c51816626c9d0dbf8, c2cfc55d9f58a1259] : List (Rule (edge c7791b74b14434f96))).get 21 8 11 (by decide) (PortOrder.turn_middle (D:=edge c7791b74b14434f96) (E:=edge c6c0ef0a18f9a26c3) (by decide) c77eec3e5bf549490 (by decide))

theorem c40dd9b63b2c3a228 : Universal (edge cdb7c6a55eca2910e) 21 :=
  combine_pieces cdb7c6a55eca2910e c7791b74b14434f96 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 2 (by exact @c2d41bf634892cbff) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c03bda88113be69ad : Rule (edge ce25d0ef2063939c2) :=
  labelled_rule ce25d0ef2063939c2 c506505ea77394bb5 cdb7c6a55eca2910e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c40dd9b63b2c3a228) (by decide) (by decide)

theorem cf8e3aefbc72e9eca : Universal (edge ce25d0ef2063939c2) 28 :=
  ScoreSeed.by_scores ([c0f60e400f3610c10, c03bda88113be69ad, c14e8198fc7b4dbcb] : List (Rule (edge ce25d0ef2063939c2))).get 28 12 18 (by decide) (PortOrder.turn_middle (D:=edge ce25d0ef2063939c2) (E:=edge c0b70f77b94a3944f) (by decide) c3e394a1862edd6a3 (by decide))

def ce059fa0bf617baf3 : Rule (edge c7058391c35b9409f) :=
  labelled_rule c7058391c35b9409f c506505ea77394bb5 ce25d0ef2063939c2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cf8e3aefbc72e9eca) (by decide) (by decide)

theorem ca4833dbbb310f1c5 : Universal (edge c7058391c35b9409f) 31 :=
  ScoreSeed.by_scores ([cb1f63e02aad87833, cfeba40afa45a0339, ce059fa0bf617baf3] : List (Rule (edge c7058391c35b9409f))).get 31 14 19 (by decide) c3dd8a558727b905e

theorem s26r0t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 0 1) 31 :=
  SingleCatalog.placed _ c7058391c35b9409f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ca4833dbbb310f1c5) (by decide)

def c8a750932dba14969 : Rule (edge c441e9ce788a1acb1) :=
  labelled_rule c441e9ce788a1acb1 c4038fb9b25c265fd cb4a6a6d461f7d7df ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cdb9c8a100f266535) (by decide) (by decide)

theorem cb5ee7f6de59d3aa6 : Universal (edge c7e0b3e6cc3e2bd3b) 22 :=
  by_window ([c30e3db3f0a3272ab, c37e7946213305963] : List (Rule (edge c7e0b3e6cc3e2bd3b))).get 22 0 11 (by decide) (by decide)

theorem c18a5bdadab43eb7c : Universal (edge c0a03dfb18563bf82) 22 :=
  combine_pieces c0a03dfb18563bf82 c7e0b3e6cc3e2bd3b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 2 (by exact @cb5ee7f6de59d3aa6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3926d9c025d28ba0 : Rule (edge c824cf30cbddc456e) :=
  labelled_rule c824cf30cbddc456e c506505ea77394bb5 c0a03dfb18563bf82 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c18a5bdadab43eb7c) (by decide) (by decide)

theorem cf6bb4b5bc83b6e39 : Universal (edge c824cf30cbddc456e) 29 :=
  ScoreSeed.by_scores ([cb80e3171196a3967, c3926d9c025d28ba0, c0eee76c05db4f718] : List (Rule (edge c824cf30cbddc456e))).get 29 12 18 (by decide) (PortOrder.turn_middle (D:=edge c824cf30cbddc456e) (E:=edge c459ef7adf85ce91e) (by decide) cf0ee6deab69a46f7 (by decide))

def c42e2b8567a6d372a : Rule (edge c441e9ce788a1acb1) :=
  labelled_rule c441e9ce788a1acb1 c506505ea77394bb5 c824cf30cbddc456e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @cf6bb4b5bc83b6e39) (by decide) (by decide)

theorem cf6cd678844ab337f : Universal (edge c441e9ce788a1acb1) 33 :=
  ScoreSeed.by_scores ([c5d854fdae070d5b3, c8a750932dba14969, c42e2b8567a6d372a] : List (Rule (edge c441e9ce788a1acb1))).get 33 15 19 (by decide) c9f651785937172ba

theorem s26r1t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 1 1) 33 :=
  SingleCatalog.placed _ c441e9ce788a1acb1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf6cd678844ab337f) (by decide)

def c8335f1b0c97c9123 : Rule (edge cf4a17475eba0dd7c) :=
  labelled_rule cf4a17475eba0dd7c c23c160a343dda29e cb4a6a6d461f7d7df ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cdb9c8a100f266535) (by decide) (by decide)

def c12779b2d14676a60 : Rule (edge c8c5882f412d794ae) :=
  labelled_rule c8c5882f412d794ae c506505ea77394bb5 c8538e0bf45ee820d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c91e6044457b2c1ba) (by decide) (by decide)

theorem c8f28aa32b5553610 : Universal (edge c8c5882f412d794ae) 26 :=
  ScoreSeed.by_scores ([c33d25edb56345041, ce0a4f577e1dfcb27, c12779b2d14676a60] : List (Rule (edge c8c5882f412d794ae))).get 26 9 13 (by decide) (PortOrder.turn_middle (D:=edge c8c5882f412d794ae) (E:=edge c82c704e57d63512f) (by decide) c0c7c5a112d2568ce (by decide))

theorem cf6e87931173cf3c5 : Universal (edge c23f267136c048f2b) 26 :=
  combine_pieces c23f267136c048f2b c8c5882f412d794ae c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @c8f28aa32b5553610) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cac26fc60ba8c849d : Rule (edge cf4a17475eba0dd7c) :=
  labelled_rule cf4a17475eba0dd7c c506505ea77394bb5 c23f267136c048f2b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cf6e87931173cf3c5) (by decide) (by decide)

theorem c70bf653c84ef35df : Universal (edge cf4a17475eba0dd7c) 35 :=
  ScoreSeed.by_scores ([c6cb566c13e484e13, c8335f1b0c97c9123, cac26fc60ba8c849d] : List (Rule (edge cf4a17475eba0dd7c))).get 35 16 19 (by decide) c52f00812be4050e6

theorem s26r2t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 2 1) 35 :=
  SingleCatalog.placed _ cf4a17475eba0dd7c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c70bf653c84ef35df) (by decide)

theorem c25d81cb544cbff1a : Universal (edge c83dbf85ec73920d6) 20 :=
  combine_pieces c83dbf85ec73920d6 ce698bd8a80ca3a8e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c9079f997192a8f3e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c68c5f5a7d20824b2 : Rule (edge c774c90de92867b5e) :=
  labelled_rule c774c90de92867b5e c318e866e782d32cc c83dbf85ec73920d6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 20 (by exact @cdc2b1b079392c4a9) (by exact @c25d81cb544cbff1a) (by decide) (by decide)

def c3ac59b67737270a3 : Rule (edge cfacdfc3be5732524) :=
  labelled_rule cfacdfc3be5732524 c4781a4657d72e7b6 c83dbf85ec73920d6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @c25d81cb544cbff1a) (by decide) (by decide)

def c828d841422d985f2 : Rule (edge c670de6d0b172736e) :=
  labelled_rule c670de6d0b172736e c506505ea77394bb5 c83dbf85ec73920d6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c25d81cb544cbff1a) (by decide) (by decide)

theorem c3be9fdebd6281ede : Universal (edge c670de6d0b172736e) 26 :=
  ScoreSeed.by_scores ([ce929ca587b06c441, c828d841422d985f2, c764b1a40ac5923d2] : List (Rule (edge c670de6d0b172736e))).get 26 11 17 (by decide) (PortOrder.turn_middle (D:=edge c670de6d0b172736e) (E:=edge cb672c5e4ca601eda) (by decide) ce59943ec0c5abe60 (by decide))

def c4cf7375f866e1f64 : Rule (edge cfacdfc3be5732524) :=
  labelled_rule cfacdfc3be5732524 c506505ea77394bb5 c670de6d0b172736e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c3be9fdebd6281ede) (by decide) (by decide)

theorem c2b13d96ef484fc2d : Universal (edge cfacdfc3be5732524) 28 :=
  ScoreSeed.by_scores ([cd4955ff26fd7b382, c3ac59b67737270a3, c4cf7375f866e1f64] : List (Rule (edge cfacdfc3be5732524))).get 28 12 19 (by decide) (PortOrder.turn_middle (D:=edge cfacdfc3be5732524) (E:=edge c64876531adb21c11) (by decide) cc316fbd067093bc6 (by decide))

def cdeb791fff5b6e715 : Rule (edge c774c90de92867b5e) :=
  labelled_rule c774c90de92867b5e c506505ea77394bb5 cfacdfc3be5732524 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c2b13d96ef484fc2d) (by decide) (by decide)

theorem cba6a1c35d2ed7ccf : Universal (edge c774c90de92867b5e) 30 :=
  ScoreSeed.by_scores ([c5f56a042e3570f69, c68c5f5a7d20824b2, cdeb791fff5b6e715] : List (Rule (edge c774c90de92867b5e))).get 30 13 19 (by decide) (PortOrder.turn_middle (D:=edge c774c90de92867b5e) (E:=edge c79c8f929dd434e9d) (by decide) c3a5f4452e6d7615e (by decide))

def ceca9576e191e1b64 : Rule (edge c40ac6f76d7b5c814) :=
  labelled_rule c40ac6f76d7b5c814 c506505ea77394bb5 c774c90de92867b5e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @cba6a1c35d2ed7ccf) (by decide) (by decide)

theorem ca2eb8b6cbeaff99c : Universal (edge c40ac6f76d7b5c814) 33 :=
  PortOrder.by_crossing ([ceca9576e191e1b64] : List (Rule (edge c40ac6f76d7b5c814))).get ([c53cea1c0edb98092, c2fa6cf83fab6affd] : List (PortOrder.Rule (edge c40ac6f76d7b5c814))).get 33 16 (by decide) (by decide) (by decide)

theorem s26r0t2 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true 0 2) 33 :=
  SingleCatalog.placed _ c40ac6f76d7b5c814 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ca2eb8b6cbeaff99c) (by decide)

theorem s26proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true r t)
    (29+2*r+2*t+s26cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c457b5b1d416396f5) 2 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s26cost r t)
  unfold s26cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s26r0t2 R ht
  exact s26tail r t _ (by omega) (by omega) R ht

noncomputable def s26 : SingleCatalog.Site :=
  ⟨"c16-028564997",c457b5b1d416396f5,2,true,s26cost,1,s26cap,fun r t => by exact @s26proved r t⟩

theorem s27pruned (j e : ℕ) (small : 12+j<20) (enough : s27coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce698bd8a80ca3a8e) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5c3635450d88ff3c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c75a1fac2b77a279c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c095aba18f9e291d5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ccdc9e6cc2abc6dec) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c670de6d0b172736e (Sum.elim (Option.elim · 2 ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c3be9fdebd6281ede) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7dc30c9306f098aa (Sum.elim (Option.elim · 2 ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([3, 4, 5]).get) false (by decide) (by decide) (by exact @c6923288140eb92d6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7794c8ae595f9b28 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cd4ec3f45a4b20f97) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c98ded2348eb81883 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cbb54f0138dd3f4eb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ef39829798ba0f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cfdaaea07c17c2f0c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c64f07dac15a4611c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2fd2323c2be7d045) (by omega)

theorem s27tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s27coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c457b5b1d416396f5)) (p:=6) (edge ce698bd8a80ca3a8e) {1} 3 ⟨s27labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge ce698bd8a80ca3a8e) {1} (by exact @c9079f997192a8f3e)
    (by omega) (by decide) (fun h => by exact @s27pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s27r0t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c457b5b1d416396f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4eb29617b8f1976e) (by decide)

theorem s27r1t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c000877a4869e6c61 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c9d975a01dd0a3443) (by decide)

theorem s27r2t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c28c2064db02515b8 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c0ca0ab3012ea320b) (by decide)

theorem s27r3t0 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c8fc2311e27f86c63 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c15386b1c3cd50a0e) (by decide)

theorem s27r0t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c7058391c35b9409f (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ca4833dbbb310f1c5) (by decide)

theorem s27r1t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c441e9ce788a1acb1 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf6cd678844ab337f) (by decide)

theorem s27r2t1 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cf4a17475eba0dd7c (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c70bf653c84ef35df) (by decide)

theorem s27r0t2 : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c40ac6f76d7b5c814 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ca2eb8b6cbeaff99c) (by decide)

theorem s27proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true r t)
    (29+2*r+2*t+s27cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c457b5b1d416396f5) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s27cost r t)
  unfold s27cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s27r0t2 R ht
  exact s27tail r t _ (by omega) (by omega) R ht

noncomputable def s27 : SingleCatalog.Site :=
  ⟨"c16-028564997",c457b5b1d416396f5,6,true,s27cost,1,s27cap,fun r t => by exact @s27proved r t⟩

theorem s62tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s62coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ceb3c105be85a9db3)) (p:=9) (edge c0d58b0047afa316c) {0} 3 ⟨s62labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c0d58b0047afa316c) {0} (by exact @c937b1ad215f22fba)
    (by omega) (by decide) (fun h => by exact @s62pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c7aa3da7d791e4afd : Universal (edge cb7dd442f5bf3f684) 20 :=
  LeafCertificates.relabel cb7dd442f5bf3f684 ce698bd8a80ca3a8e ([1, 0, 9, 10, 11, 2, 3, 4, 5, 6, 7, 8]).get false (by decide) (by decide) (by exact @c9079f997192a8f3e) (by decide)

theorem cd2e83b9535417625 : Universal (edge c342c820ad9f2767a) 20 :=
  combine_pieces c342c820ad9f2767a cb7dd442f5bf3f684 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @c7aa3da7d791e4afd) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb11aa4549066ac18 : Rule (edge ceb3c105be85a9db3) :=
  labelled_rule ceb3c105be85a9db3 c506505ea77394bb5 c342c820ad9f2767a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd2e83b9535417625) (by decide) (by decide)

theorem c8bbc426328a5e165 : Universal (edge ceb3c105be85a9db3) 29 :=
  ScoreSeed.by_scores ([ce8433bb3f8a9f474, cb11aa4549066ac18] : List (Rule (edge ceb3c105be85a9db3))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge ceb3c105be85a9db3) (E:=edge cb7f6356535de8b7c) (by decide) c2eb60c0084d8e981 (by decide))

theorem s62r0t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 0 0) 29 :=
  SingleCatalog.placed _ ceb3c105be85a9db3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c8bbc426328a5e165) (by decide)

theorem c93a92cc1e9d21d55 : Universal (edge cd9863305b5dd4a6c) 14 :=
  combine_pieces cd9863305b5dd4a6c cb23c182c358a1c85 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9]).get
    14 2 (by exact @cf33c9a4adf39e0a3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def caef2bb2ba671a8a4 : Rule (edge ce43eb8ab345a389c) :=
  labelled_rule ce43eb8ab345a389c c506505ea77394bb5 cd9863305b5dd4a6c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c93a92cc1e9d21d55) (by decide) (by decide)

theorem c7db14a3cdf135b82 : Universal (edge ce43eb8ab345a389c) 22 :=
  ScoreSeed.by_scores ([cea205d783831f785, caef2bb2ba671a8a4, c93d2bff38981f16f] : List (Rule (edge ce43eb8ab345a389c))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge ce43eb8ab345a389c) (E:=edge cd2e9bbc16c1ffafe) (by decide) c2670fcc2d756fc28 (by decide))

theorem ce1d8aa556acdbb26 : Universal (edge cb643490d443596db) 22 :=
  combine_pieces cb643490d443596db ce43eb8ab345a389c ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @c7db14a3cdf135b82) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c575494a0ea0e13f5 : Rule (edge c25d1303d4d8e8fea) :=
  labelled_rule c25d1303d4d8e8fea c506505ea77394bb5 cb643490d443596db ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce1d8aa556acdbb26) (by decide) (by decide)

theorem c16841f05d92f65ca : Universal (edge c25d1303d4d8e8fea) 31 :=
  ScoreSeed.by_scores ([cdf6112663420e2e2, c575494a0ea0e13f5] : List (Rule (edge c25d1303d4d8e8fea))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge c25d1303d4d8e8fea) (E:=edge ce4a907dec040f366) (by decide) cf95f8006613e9c54 (by decide))

theorem s62r1t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c25d1303d4d8e8fea (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c16841f05d92f65ca) (by decide)

theorem c0efca2134b7ba768 : Universal (edge c07d0f5116a978073) 24 :=
  combine_pieces c07d0f5116a978073 ce3b207055d6045f0 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @c42de7ee12a8a8170) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c6ab0be14f2c87c11 : Rule (edge c6d22045f0fb2d881) :=
  labelled_rule c6d22045f0fb2d881 c506505ea77394bb5 c07d0f5116a978073 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c0efca2134b7ba768) (by decide) (by decide)

theorem c1ac82326b5d903c6 : Universal (edge c6d22045f0fb2d881) 33 :=
  ScoreSeed.by_scores ([ca534952ea68cec6c, c6ab0be14f2c87c11, c5ee01b569e302b54] : List (Rule (edge c6d22045f0fb2d881))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c6d22045f0fb2d881) (E:=edge c61c948bc22cbf012) (by decide) c9165d3f8455aacb8 (by decide))

theorem s62r2t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c6d22045f0fb2d881 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c1ac82326b5d903c6) (by decide)

theorem c2f37685e926cc706 : Universal (edge cdf949d4c2fb73aaa) 24 :=
  combine_pieces cdf949d4c2fb73aaa c4412e8b2591babeb ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @cdaeb21705587cf40) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c1aa9ee6ac98daf4d : Rule (edge c68a112f383ec1ee3) :=
  labelled_rule c68a112f383ec1ee3 c506505ea77394bb5 cdf949d4c2fb73aaa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c2f37685e926cc706) (by decide) (by decide)

theorem c4602f230ea245418 : Universal (edge c68a112f383ec1ee3) 35 :=
  ScoreSeed.by_scores ([cc8bff9ea3c8e51af, c1aa9ee6ac98daf4d, c6e1983bce0365965] : List (Rule (edge c68a112f383ec1ee3))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c68a112f383ec1ee3) (E:=edge c58be9314cbfd3208) (by decide) c6d3ee8941b74b149 (by decide))

theorem s62r3t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c68a112f383ec1ee3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4602f230ea245418) (by decide)

def cb77b15f6700a05fa : Rule (edge c57840bf6360162ea) :=
  labelled_rule c57840bf6360162ea c506505ea77394bb5 cc8d4001fa084bfa3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c29d05cb6ce0433a1) (by decide) (by decide)

theorem ca027e09e0160a5bf : Universal (edge c57840bf6360162ea) 27 :=
  by_window ([c53d89b459f789ac5, cb77b15f6700a05fa, cfa3c66cecd518f37] : List (Rule (edge c57840bf6360162ea))).get 27 0 12 (by decide) (by decide)

theorem c2b35f600f4b2a8fa : Universal (edge c89d824f5ba0ca507) 27 :=
  combine_pieces c89d824f5ba0ca507 c57840bf6360162ea ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 4 (by exact @ca027e09e0160a5bf) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c4766c68e0754e7cd : Rule (edge cf1a80b391e4d7c5d) :=
  labelled_rule cf1a80b391e4d7c5d c506505ea77394bb5 c89d824f5ba0ca507 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c2b35f600f4b2a8fa) (by decide) (by decide)

theorem cb8b3dcdba29eeed0 : Universal (edge cf1a80b391e4d7c5d) 37 :=
  ScoreSeed.by_scores ([c0a52c8829ddf3274, c4766c68e0754e7cd, cd14dd96d031126ba] : List (Rule (edge cf1a80b391e4d7c5d))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge cf1a80b391e4d7c5d) (E:=edge cffe3bdfe7958e9e4) (by decide) cb677f83cdd00733d (by decide))

theorem s62r4t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 4 0) 37 :=
  SingleCatalog.placed _ cf1a80b391e4d7c5d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb8b3dcdba29eeed0) (by decide)

theorem c864663e5dce75c6c : Universal (edge c05e19a91bd62e826) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c05e19a91bd62e826))).get ([c80f535e3a60d8e33, c4298a68f0f4743a5, cbaf9d12081db8f24] : List (PortOrder.Rule (edge c05e19a91bd62e826))).get 39 19 (by decide) (by decide) (by decide)

theorem s62r4t1 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 4 1) 39 :=
  SingleCatalog.placed _ c05e19a91bd62e826 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c864663e5dce75c6c) (by decide)

theorem s62proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true r t)
    (29+2*r+2*t+s62cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s62cost r t)
  unfold s62cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s62r0t3 R ht
  exact s62tail r t _ (by omega) (by omega) R ht

noncomputable def s62 : SingleCatalog.Site :=
  ⟨"c16-133639108",ceb3c105be85a9db3,9,true,s62cost,1,s62cap,fun r t => by exact @s62proved r t⟩

theorem s64tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s64coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c8f2283c0d172506b)) (p:=9) (edge c27421a4b97358ed8) {0} 3 ⟨s64labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c27421a4b97358ed8) {0} (by exact @c354b5518abf356b8)
    (by omega) (by decide) (fun h => by exact @s64pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c140ffa5cdc096861 : Universal (edge c055d5a50e0061a7d) 22 :=
  ScoreSeed.by_scores ([cd34ceaabb493044f, c7e06edcf253a87a4, ce4adf977e84b90e0] : List (Rule (edge c055d5a50e0061a7d))).get 22 10 13 (by decide) (PortOrder.turn_middle (D:=edge c055d5a50e0061a7d) (E:=edge c9905e98c4b45871a) (by decide) c10f7fe08b2bd4ef8 (by decide))

theorem c48ffb449b9de2a8f : Universal (edge c179f3658adef85c1) 22 :=
  combine_pieces c179f3658adef85c1 c055d5a50e0061a7d c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @c140ffa5cdc096861) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7fd8087509c155cd : Rule (edge c8f2283c0d172506b) :=
  labelled_rule c8f2283c0d172506b c506505ea77394bb5 c179f3658adef85c1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c48ffb449b9de2a8f) (by decide) (by decide)

def cea6725d122930a59 : Rule (edge c8f2283c0d172506b) :=
  labelled_rule c8f2283c0d172506b c6908af8c87dfe9b6 cb7dd442f5bf3f684 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c7aa3da7d791e4afd) (by decide) (by decide)

theorem c9a0144324ed8b325 : Universal (edge c8f2283c0d172506b) 29 :=
  ScoreSeed.by_scores ([ca863eaedaa53bac8, c7fd8087509c155cd, cea6725d122930a59] : List (Rule (edge c8f2283c0d172506b))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c8f2283c0d172506b) (E:=edge c5fa1f39b61fb5ab4) (by decide) ccd795b73dd3cfb12 (by decide))

theorem s64r0t0 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c8f2283c0d172506b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c9a0144324ed8b325) (by decide)

theorem c3e5ccbf488f1f732 : Universal (edge caa91047df0ef5f6a) 24 :=
  ScoreSeed.by_scores ([c22dfe0a16fd64a15, c5f3fe11265e88e80] : List (Rule (edge caa91047df0ef5f6a))).get 24 11 15 (by decide) (PortOrder.turn_middle (D:=edge caa91047df0ef5f6a) (E:=edge c3d7dd182f390a283) (by decide) c31e336132c5aa7a1 (by decide))

theorem c44aa6b33002d131d : Universal (edge c0a7a6030645344ed) 24 :=
  combine_pieces c0a7a6030645344ed caa91047df0ef5f6a c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c3e5ccbf488f1f732) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c393af277f1f28443 : Rule (edge c132456f66e24b7b1) :=
  labelled_rule c132456f66e24b7b1 c506505ea77394bb5 c0a7a6030645344ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c44aa6b33002d131d) (by decide) (by decide)

def ce99f28ef9181c150 : Rule (edge c132456f66e24b7b1) :=
  labelled_rule c132456f66e24b7b1 c6908af8c87dfe9b6 ce43eb8ab345a389c ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c7db14a3cdf135b82) (by decide) (by decide)

theorem cf38403f048874e1a : Universal (edge c132456f66e24b7b1) 31 :=
  ScoreSeed.by_scores ([c6843efaf8b962d5f, c393af277f1f28443, ce99f28ef9181c150] : List (Rule (edge c132456f66e24b7b1))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge c132456f66e24b7b1) (E:=edge c0ffe3baf5b4eb90e) (by decide) c50a659526b21c17b (by decide))

theorem s64r1t0 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c132456f66e24b7b1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cf38403f048874e1a) (by decide)

theorem c93e708cbc84b5e2a : Universal (edge c8bd4f392e785c5a0) 18 :=
  combine_pieces c8bd4f392e785c5a0 c1f1934c017ea34be c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11]).get
    18 2 (by exact @ca5aaad5fef0cad89) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd1d2b551cb5f2abd : Rule (edge c5b4921c580cf1637) :=
  labelled_rule c5b4921c580cf1637 c506505ea77394bb5 c8bd4f392e785c5a0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c93e708cbc84b5e2a) (by decide) (by decide)

theorem ce5012462dbf645b7 : Universal (edge c5b4921c580cf1637) 26 :=
  ScoreSeed.by_scores ([c98dc201cdd8d45a5, cd1d2b551cb5f2abd, c428ddb41def9617d] : List (Rule (edge c5b4921c580cf1637))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge c5b4921c580cf1637) (E:=edge c18c0af3bf09e3320) (by decide) cf9f78ecc8fe1d525 (by decide))

theorem cd3c92d1d904e448b : Universal (edge c247cad0da0952d60) 26 :=
  combine_pieces c247cad0da0952d60 c5b4921c580cf1637 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @ce5012462dbf645b7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd4122948670e3e69 : Rule (edge ca5a0400fcc0e3d42) :=
  labelled_rule ca5a0400fcc0e3d42 c506505ea77394bb5 c247cad0da0952d60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cd3c92d1d904e448b) (by decide) (by decide)

theorem c9f0ca8d59dae1660 : Universal (edge ca5a0400fcc0e3d42) 33 :=
  ScoreSeed.by_scores ([c7b7ad56f9ec02013, cd4122948670e3e69, c1bcbf6a56861c51c] : List (Rule (edge ca5a0400fcc0e3d42))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge ca5a0400fcc0e3d42) (E:=edge c59e32388179f49bf) (by decide) cdd430590421e7550 (by decide))

theorem s64r2t0 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 2 0) 33 :=
  SingleCatalog.placed _ ca5a0400fcc0e3d42 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9f0ca8d59dae1660) (by decide)

def cf0937fe0ed65e5bc : Rule (edge c8151c20f6c22c3b6) :=
  labelled_rule c8151c20f6c22c3b6 c6908af8c87dfe9b6 c4412e8b2591babeb ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 24 (by exact @cad6b16d14ebaaee9) (by exact @cdaeb21705587cf40) (by decide) (by decide)

theorem ca1658921b1d3199a : Universal (edge c7907324dcfe2268b) 28 :=
  combine_pieces c7907324dcfe2268b cf684dc7788524fbe c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @cc459e244e3dcfc82) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c41c3a08b7d85442b : Rule (edge c8151c20f6c22c3b6) :=
  labelled_rule c8151c20f6c22c3b6 c506505ea77394bb5 c7907324dcfe2268b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @ca1658921b1d3199a) (by decide) (by decide)

theorem cf5115c602837c121 : Universal (edge c8151c20f6c22c3b6) 35 :=
  ScoreSeed.by_scores ([cb2f066103c599517, cf0937fe0ed65e5bc, c41c3a08b7d85442b, cd3fad070353da459] : List (Rule (edge c8151c20f6c22c3b6))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c8151c20f6c22c3b6) (E:=edge c2bbec55985ee7ffa) (by decide) ce8965cae8ace156a (by decide))

theorem s64r3t0 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c8151c20f6c22c3b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cf5115c602837c121) (by decide)

theorem c6fb44c2bf907f7be : Universal (edge c93035bbfda910b41) 23 :=
  ScoreSeed.by_scores ([c918ff811fad0f82b, c73337056ad7d744d, cd517eb52782cbfa9] : List (Rule (edge c93035bbfda910b41))).get 23 10 13 (by decide) (PortOrder.turn_middle (D:=edge c93035bbfda910b41) (E:=edge ce31984ca6c428949) (by decide) cfcb92c5682cc0dea (by decide))

theorem c617d6781a3220c1d : Universal (edge c14f53876b40be975) 23 :=
  combine_pieces c14f53876b40be975 c93035bbfda910b41 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 2 (by exact @c6fb44c2bf907f7be) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7b76e9ef35afd784 : Rule (edge cd030d8c732312af1) :=
  labelled_rule cd030d8c732312af1 c506505ea77394bb5 c14f53876b40be975 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c617d6781a3220c1d) (by decide) (by decide)

def c4f10cd581e5b527a : Rule (edge c710094857df83c66) :=
  labelled_rule c710094857df83c66 c506505ea77394bb5 c5b5d21c1d61d3b11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c4ffb5cd9a453d2cc) (by decide) (by decide)

theorem c84198e2d7a4ceb9d : Universal (edge c710094857df83c66) 22 :=
  ScoreSeed.by_scores ([ca0b7332d1214adc7, c4f10cd581e5b527a, c2f78b3c5e541555f] : List (Rule (edge c710094857df83c66))).get 22 9 11 (by decide) c263eada6c1276a4d

def cbbe9d46e453e98ad : Rule (edge cd030d8c732312af1) :=
  labelled_rule cd030d8c732312af1 c6908af8c87dfe9b6 c710094857df83c66 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c84198e2d7a4ceb9d) (by decide) (by decide)

theorem c99977f4da7e568c8 : Universal (edge cd030d8c732312af1) 31 :=
  ScoreSeed.by_scores ([cda4c388976ac797f, c7b76e9ef35afd784, cbbe9d46e453e98ad] : List (Rule (edge cd030d8c732312af1))).get 31 14 21 (by decide) c9346db107483d26a

theorem s64r0t1 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 0 1) 31 :=
  SingleCatalog.placed _ cd030d8c732312af1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c99977f4da7e568c8) (by decide)

theorem c0cbf7a662567f4d0 : Universal (edge c4ce9c0f27587c0e0) 24 :=
  ScoreSeed.by_scores ([cd472373f732a4a86, c1fd8c53098deadcf, c015c0e56f7df92f1] : List (Rule (edge c4ce9c0f27587c0e0))).get 24 10 15 (by decide) (PortOrder.turn_middle (D:=edge c4ce9c0f27587c0e0) (E:=edge ccb96d07aacf16541) (by decide) c76590ce1daeb307e (by decide))

theorem c01f8a8544dd71bce : Universal (edge c9748e498f5dd49f4) 24 :=
  combine_pieces c9748e498f5dd49f4 c4ce9c0f27587c0e0 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @c0cbf7a662567f4d0) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3a089fdbe54550b4 : Rule (edge c7f1f3846ce97174d) :=
  labelled_rule c7f1f3846ce97174d c506505ea77394bb5 c9748e498f5dd49f4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c01f8a8544dd71bce) (by decide) (by decide)

theorem cc0d08c5d43208f0f : Universal (edge c7f1f3846ce97174d) 33 :=
  ScoreSeed.by_scores ([c1c3e6a54c966e4e8, c3a089fdbe54550b4, cf435efce28509f68] : List (Rule (edge c7f1f3846ce97174d))).get 33 15 21 (by decide) cc79d893e966dcd66

theorem s64r1t1 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c7f1f3846ce97174d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc0d08c5d43208f0f) (by decide)

theorem ca2bc0bbe72a8d87a : Universal (edge c7462eb297ffd9ed3) 26 :=
  ScoreSeed.by_scores ([c55ac2be6d60db9cd, c5538767e61d2a764, c321b7b60efb784c5] : List (Rule (edge c7462eb297ffd9ed3))).get 26 11 15 (by decide) (PortOrder.turn_middle (D:=edge c7462eb297ffd9ed3) (E:=edge c020369e62054396b) (by decide) c94eb3f356436f6f0 (by decide))

theorem c17ec47327a923182 : Universal (edge ce8198ae94dbd3baf) 26 :=
  combine_pieces ce8198ae94dbd3baf c7462eb297ffd9ed3 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @ca2bc0bbe72a8d87a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7b2fd5714af76224 : Rule (edge cadc0693998f63fc5) :=
  labelled_rule cadc0693998f63fc5 c506505ea77394bb5 ce8198ae94dbd3baf ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c17ec47327a923182) (by decide) (by decide)

theorem c8768c24d6af59b7c : Universal (edge cadc0693998f63fc5) 35 :=
  ScoreSeed.by_scores ([c86e94033fd0a393f, c7b2fd5714af76224, ce5af763be9cd9e67] : List (Rule (edge cadc0693998f63fc5))).get 35 16 21 (by decide) ca997e7a5bba9e67c

theorem s64r2t1 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 2 1) 35 :=
  SingleCatalog.placed _ cadc0693998f63fc5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c8768c24d6af59b7c) (by decide)

def ca7095fae10bf35da : Rule (edge c39c22d39af488b2e) :=
  labelled_rule c39c22d39af488b2e c506505ea77394bb5 c463ee6684486b174 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c292d99dc86729ad8) (by decide) (by decide)

theorem c0c0c00aeade3bc93 : Universal (edge c39c22d39af488b2e) 25 :=
  ScoreSeed.by_scores ([ce106ce9dedd77420, ca7095fae10bf35da, c3e66dc630f793388] : List (Rule (edge c39c22d39af488b2e))).get 25 11 15 (by decide) c1ba53a731c3d11a6

theorem cdcbba3419f148ff4 : Universal (edge caa44fd2cb717f6b6) 25 :=
  combine_pieces caa44fd2cb717f6b6 c39c22d39af488b2e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 2 (by exact @c0c0c00aeade3bc93) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cabdb69d293b1a50e : Rule (edge c2572dbfed031dcd9) :=
  labelled_rule c2572dbfed031dcd9 c506505ea77394bb5 caa44fd2cb717f6b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cdcbba3419f148ff4) (by decide) (by decide)

theorem c6dd02d1ed3cf9e3c : Universal (edge c2572dbfed031dcd9) 33 :=
  PortOrder.by_crossing ([cabdb69d293b1a50e] : List (Rule (edge c2572dbfed031dcd9))).get ([c4dd2bb25498c5464, c059653578021f451] : List (PortOrder.Rule (edge c2572dbfed031dcd9))).get 33 16 (by decide) (by decide) (by decide)

theorem s64r0t2 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c2572dbfed031dcd9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c6dd02d1ed3cf9e3c) (by decide)

theorem c07e86702de759b35 : Universal (edge c153b3d2def4c6c1f) 26 :=
  ScoreSeed.by_scores ([c5d7cf905fbd083b2, c76177eecb5d46703, c2fa427883f1f597a] : List (Rule (edge c153b3d2def4c6c1f))).get 26 11 15 (by decide) c56523b991f8cc3a3

theorem ccc9ec4270a7283b9 : Universal (edge c779ee4811c5ced6c) 26 :=
  combine_pieces c779ee4811c5ced6c c153b3d2def4c6c1f c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @c07e86702de759b35) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ccf9dd310f61f9df8 : Rule (edge c61f93bbdb1102c26) :=
  labelled_rule c61f93bbdb1102c26 c506505ea77394bb5 c779ee4811c5ced6c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ccc9ec4270a7283b9) (by decide) (by decide)

theorem c31ec180137b1c92b : Universal (edge c61f93bbdb1102c26) 35 :=
  PortOrder.by_crossing ([ccf9dd310f61f9df8] : List (Rule (edge c61f93bbdb1102c26))).get ([c66638513c54c22ff, ced5c9840f79193ba] : List (PortOrder.Rule (edge c61f93bbdb1102c26))).get 35 17 (by decide) (by decide) (by decide)

theorem s64r1t2 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c61f93bbdb1102c26 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c31ec180137b1c92b) (by decide)

theorem c9bd502fd4b35c67d : Universal (edge c6cfb2477c1e0799d) 18 :=
  by_window ([c7b0f27f5fd53aa2d, c3ea327a9acb2e6d2] : List (Rule (edge c6cfb2477c1e0799d))).get 18 0 8 (by decide) (by decide)

theorem c40b4a7d4c0024c15 : Universal (edge c414edf36d33f06ca) 18 :=
  combine_pieces c414edf36d33f06ca c6cfb2477c1e0799d c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c9bd502fd4b35c67d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c46aa797b13e324f9 : Rule (edge c0f4d735e87830fcd) :=
  labelled_rule c0f4d735e87830fcd c506505ea77394bb5 c414edf36d33f06ca ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c40b4a7d4c0024c15) (by decide) (by decide)

theorem c6d6f7784bd17854a : Universal (edge c0f4d735e87830fcd) 23 :=
  ScoreSeed.by_scores ([c48383c9036173fcc, ce1dd2fe850fc9f5d, c46aa797b13e324f9] : List (Rule (edge c0f4d735e87830fcd))).get 23 8 11 (by decide) c4847f0925e820a88

def c1f87f3b5625f6343 : Rule (edge cf24b2edfa8e06b58) :=
  labelled_rule cf24b2edfa8e06b58 c506505ea77394bb5 c0f4d735e87830fcd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c6d6f7784bd17854a) (by decide) (by decide)

theorem ce9bbb32a0a544855 : Universal (edge cf24b2edfa8e06b58) 27 :=
  ScoreSeed.by_scores ([c019b492d225063ed, cab3da8b78486455f, c1f87f3b5625f6343] : List (Rule (edge cf24b2edfa8e06b58))).get 27 12 15 (by decide) cb2f5807b3b390a06

theorem c11390ef9372023b9 : Universal (edge c330807dfb56c694a) 27 :=
  combine_pieces c330807dfb56c694a cf24b2edfa8e06b58 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 2 (by exact @ce9bbb32a0a544855) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c56ad5ec4e49a2b67 : Rule (edge ca8b4e0829b208f73) :=
  labelled_rule ca8b4e0829b208f73 c506505ea77394bb5 c330807dfb56c694a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c11390ef9372023b9) (by decide) (by decide)

theorem c10ddc6a78f5934b3 : Universal (edge ca8b4e0829b208f73) 35 :=
  PortOrder.by_crossing ([c56ad5ec4e49a2b67] : List (Rule (edge ca8b4e0829b208f73))).get ([cd20f6f47c47f9f51, c76227a3ae1bcb623] : List (PortOrder.Rule (edge ca8b4e0829b208f73))).get 35 17 (by decide) (by decide) (by decide)

theorem s64r0t3 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 0 3) 35 :=
  SingleCatalog.placed _ ca8b4e0829b208f73 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c10ddc6a78f5934b3) (by decide)

theorem s64proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true r t)
    (29+2*r+2*t+s64cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s64cost r t)
  unfold s64cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r1t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s64r0t3 R ht
  exact s64tail r t _ (by omega) (by omega) R ht

noncomputable def s64 : SingleCatalog.Site :=
  ⟨"c16-133639144",c8f2283c0d172506b,9,true,s64cost,1,s64cap,fun r t => by exact @s64proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

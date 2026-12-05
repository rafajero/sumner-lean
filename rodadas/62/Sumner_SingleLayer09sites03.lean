import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x07
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c966b82ea4a088f7e : Rule (edge ce3f9bac61ab73c7b) :=
  labelled_rule ce3f9bac61ab73c7b c16d34165eb312a2c c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c1674d40d7c57f7a8) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c51b5099c1a461c88 : Universal (edge ce3f9bac61ab73c7b) 21 :=
  ScoreSeed.by_scores ([c966b82ea4a088f7e, c6aecdca064139314] : List (Rule (edge ce3f9bac61ab73c7b))).get 21 10 12 (by decide) (PortOrder.turn_middle (D:=edge ce3f9bac61ab73c7b) (E:=edge c341e2518fe2d79e5) (by decide) c1f725c3438105980 (by decide))

theorem s97tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s97coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c056098cd0ff0f048)) (p:=3) (edge ce3f9bac61ab73c7b) {2} 3 ⟨s97labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge ce3f9bac61ab73c7b) {2} (by exact @c51b5099c1a461c88)
    (by omega) (by decide) (fun h => by exact @s97pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c28e048f92178fc43 : Rule (edge c056098cd0ff0f048) :=
  labelled_rule c056098cd0ff0f048 c506505ea77394bb5 c8a7ddaad78ab834f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @caa07188a2b174d05) (by decide) (by decide)

theorem c444c9a0ddfcbef1a : Universal (edge c056098cd0ff0f048) 29 :=
  ScoreSeed.by_scores ([cb416eb1bdbf1c956, c28e048f92178fc43] : List (Rule (edge c056098cd0ff0f048))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge c056098cd0ff0f048) (E:=edge c3afcb9c9e4d88ed1) (by decide) c7888db9e1cc6d86e (by decide))

theorem s97r0t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 0 0) 29 :=
  SingleCatalog.placed _ c056098cd0ff0f048 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c444c9a0ddfcbef1a) (by decide)

theorem cc2caaca017f7f63a : Universal (edge cdc26d1f91106a9c7) 21 :=
  combine_pieces cdc26d1f91106a9c7 cdb988f8beddd5e25 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 10 (by exact @c11a0fc987dbad11d) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c6cbed5c49a3e7a8a : Rule (edge ca0135462ff8a0f3c) :=
  labelled_rule ca0135462ff8a0f3c c506505ea77394bb5 cdc26d1f91106a9c7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc2caaca017f7f63a) (by decide) (by decide)

theorem c4a1f12c210837b14 : Universal (edge ca0135462ff8a0f3c) 33 :=
  ScoreSeed.by_scores ([cf39eb57708695f2a, c6cbed5c49a3e7a8a] : List (Rule (edge ca0135462ff8a0f3c))).get 33 14 20 (by decide) (PortOrder.turn_middle (D:=edge ca0135462ff8a0f3c) (E:=edge c00c099fa70ac283e) (by decide) c133a8312e84a43b6 (by decide))

theorem s97r2t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 2 0) 33 :=
  SingleCatalog.placed _ ca0135462ff8a0f3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4a1f12c210837b14) (by decide)

def c298716e7889dca27 : Rule (edge cfda74c15440ffff3) :=
  labelled_rule cfda74c15440ffff3 c610b7f39ce6e06a1 ce3f9bac61ab73c7b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 21 (by exact @c3ce7e2d578d5b7e1) (by exact @c51b5099c1a461c88) (by decide) (by decide)

theorem cb5ba649fbc566c26 : Universal (edge cfda74c15440ffff3) 35 :=
  ScoreSeed.by_scores ([cbd65b5eeb0504ace, ced5859fe5cbbc169, c298716e7889dca27] : List (Rule (edge cfda74c15440ffff3))).get 35 15 20 (by decide) (PortOrder.turn_middle (D:=edge cfda74c15440ffff3) (E:=edge c68e45607f6d17e33) (by decide) ca2cacc35781e6eac (by decide))

theorem s97r3t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 3 0) 35 :=
  SingleCatalog.placed _ cfda74c15440ffff3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cb5ba649fbc566c26) (by decide)

def cc7271041fd87fbe8 : Rule (edge c5a60a7088013fbff) :=
  labelled_rule c5a60a7088013fbff c8fc51f7eb37c7936 ce3f9bac61ab73c7b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 21 (by exact @c9a42a21c55c730d0) (by exact @c51b5099c1a461c88) (by decide) (by decide)

theorem cdf8f30ee1cfe834d : Universal (edge c5a60a7088013fbff) 37 :=
  ScoreSeed.by_scores ([c1d648676d48aec36, c65008b28f2f952be, cc7271041fd87fbe8] : List (Rule (edge c5a60a7088013fbff))).get 37 16 20 (by decide) (PortOrder.turn_middle (D:=edge c5a60a7088013fbff) (E:=edge cd308cb5a10ad044c) (by decide) cdb8ace772393126a (by decide))

theorem s97r4t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 4 0) 37 :=
  SingleCatalog.placed _ c5a60a7088013fbff (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cdf8f30ee1cfe834d) (by decide)

def c79fb117f8e48903f : Rule (edge cbe1623cbd01f8912) :=
  labelled_rule cbe1623cbd01f8912 c506505ea77394bb5 cf99d73d38cc6a54f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c95f5e7c1e4378f7d) (by decide) (by decide)

def c1a5c401db2c3d61c : Rule (edge cbe1623cbd01f8912) :=
  labelled_rule cbe1623cbd01f8912 c0ac2352b3caf5ecb ce3f9bac61ab73c7b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 21 (by exact @ca55cf2462b51fe6b) (by exact @c51b5099c1a461c88) (by decide) (by decide)

theorem cd9e70a9673335ddb : Universal (edge cbe1623cbd01f8912) 39 :=
  ScoreSeed.by_scores ([c896d058553d974b6, c79fb117f8e48903f, c1a5c401db2c3d61c] : List (Rule (edge cbe1623cbd01f8912))).get 39 17 20 (by decide) (PortOrder.turn_middle (D:=edge cbe1623cbd01f8912) (E:=edge cc6d5dace777ae28f) (by decide) c8f8dcdf1af6ba15a (by decide))

theorem s97r5t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 5 0) 39 :=
  SingleCatalog.placed _ cbe1623cbd01f8912 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd9e70a9673335ddb) (by decide)

theorem c7d8c51490bd20ed8 : Universal (edge c6785a221053d9e09) 18 :=
  combine_pieces c6785a221053d9e09 c25d04055ace3cbe0 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    18 6 (by exact @c55baf820a657fcf2) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c57a92e72bc35ea07 : Rule (edge c4f09fed343013402) :=
  labelled_rule c4f09fed343013402 c506505ea77394bb5 c6785a221053d9e09 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7d8c51490bd20ed8) (by decide) (by decide)

theorem ca48af7f2a928d900 : Universal (edge c4f09fed343013402) 31 :=
  ScoreSeed.by_scores ([cbe97bbdd8358e4c5, c57a92e72bc35ea07] : List (Rule (edge c4f09fed343013402))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge c4f09fed343013402) (E:=edge cff31dceb4081c4da) (by decide) cc6b9bcff81dc9c04 (by decide))

theorem s97r0t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c4f09fed343013402 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ca48af7f2a928d900) (by decide)

def ce188d08da1eb5749 : Rule (edge c216b86360dbfa03e) :=
  labelled_rule c216b86360dbfa03e c506505ea77394bb5 c9337a0ebc2a6a7e9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c40cce21013d5d4be) (by decide) (by decide)

theorem ca71cd9830090cbca : Universal (edge c216b86360dbfa03e) 20 :=
  by_window ([c970e1b884b1d4b9f, ce188d08da1eb5749, cbe0b17157154569d] : List (Rule (edge c216b86360dbfa03e))).get 20 0 10 (by decide) (by decide)

theorem c80ee46035e6077e2 : Universal (edge c8504290e3c04547b) 20 :=
  combine_pieces c8504290e3c04547b c216b86360dbfa03e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 6 (by exact @ca71cd9830090cbca) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c5836ff189a980551 : Rule (edge cf21daef03f6fc13a) :=
  labelled_rule cf21daef03f6fc13a c506505ea77394bb5 c8504290e3c04547b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c80ee46035e6077e2) (by decide) (by decide)

theorem c258a7aaa1930b608 : Universal (edge cf21daef03f6fc13a) 33 :=
  ScoreSeed.by_scores ([c4da4aa1ff3d474c0, c5836ff189a980551] : List (Rule (edge cf21daef03f6fc13a))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge cf21daef03f6fc13a) (E:=edge cba83d60c97f75e26) (by decide) cf6ea25ee4ce70ba7 (by decide))

theorem s97r1t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 1 1) 33 :=
  SingleCatalog.placed _ cf21daef03f6fc13a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c258a7aaa1930b608) (by decide)

theorem ccc54e2737cb3d616 : Universal (edge c983b27a99295ecac) 21 :=
  combine_pieces c983b27a99295ecac ce3f9bac61ab73c7b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    21 1 (by exact @c51b5099c1a461c88) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cdf8937df8b463ef2 : Rule (edge ce3be0f5e05f280da) :=
  labelled_rule ce3be0f5e05f280da c23c160a343dda29e c983b27a99295ecac ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 21 (by exact @c3eac7d81e22cfc6b) (by exact @ccc54e2737cb3d616) (by decide) (by decide)

theorem ca68ac751bfa7e9f7 : Universal (edge ce3be0f5e05f280da) 35 :=
  ScoreSeed.by_scores ([cc3208ee96acd1c06, ce2d2444785c926ad, cdf8937df8b463ef2] : List (Rule (edge ce3be0f5e05f280da))).get 35 15 20 (by decide) (PortOrder.turn_middle (D:=edge ce3be0f5e05f280da) (E:=edge ccc965bdee531f0bb) (by decide) cbe9097cccc47d183 (by decide))

theorem s97r2t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 2 1) 35 :=
  SingleCatalog.placed _ ce3be0f5e05f280da (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca68ac751bfa7e9f7) (by decide)

theorem caf8fd07e610c3279 : Universal (edge ca41d9976cf682a49) 23 :=
  combine_pieces ca41d9976cf682a49 cc51c79cd9b6c50fd c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 10 (by exact @cb43008a0a0bc7dd5) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c9b7b69395fe021d7 : Rule (edge c599a3809170943c0) :=
  labelled_rule c599a3809170943c0 c506505ea77394bb5 ca41d9976cf682a49 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @caf8fd07e610c3279) (by decide) (by decide)

def cc7f19a8d80b4dca5 : Rule (edge c599a3809170943c0) :=
  labelled_rule c599a3809170943c0 c610b7f39ce6e06a1 c983b27a99295ecac ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 21 (by exact @c3ce7e2d578d5b7e1) (by exact @ccc54e2737cb3d616) (by decide) (by decide)

theorem c6a9ad5332f5d2de4 : Universal (edge c599a3809170943c0) 37 :=
  ScoreSeed.by_scores ([c0c038638594d3481, c9b7b69395fe021d7, cc7f19a8d80b4dca5] : List (Rule (edge c599a3809170943c0))).get 37 16 20 (by decide) (PortOrder.turn_middle (D:=edge c599a3809170943c0) (E:=edge c3edb7b715fa51c5f) (by decide) cbbea7a9f3377bdd2 (by decide))

theorem s97r3t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 3 1) 37 :=
  SingleCatalog.placed _ c599a3809170943c0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c6a9ad5332f5d2de4) (by decide)

def caaa80fb512f12761 : Rule (edge c959c34a28b937eeb) :=
  labelled_rule c959c34a28b937eeb c318e866e782d32cc c4f1578ecf133c2c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @cd00ec0c16a7621e7) (by decide) (by decide)

theorem c7c42038df25dbc3d : Universal (edge c959c34a28b937eeb) 17 :=
  by_window ([ca0516708542abfc8, c58f00b4ae0c17273, caaa80fb512f12761] : List (Rule (edge c959c34a28b937eeb))).get 17 0 8 (by decide) (by decide)

def ce4a1a512d17f9b56 : Rule (edge c4d841c24cbc14026) :=
  labelled_rule c4d841c24cbc14026 c506505ea77394bb5 c959c34a28b937eeb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7c42038df25dbc3d) (by decide) (by decide)

theorem c0d69ddad96d03536 : Universal (edge c4d841c24cbc14026) 20 :=
  by_window ([c6dde32d121ceb52b, ce4a1a512d17f9b56] : List (Rule (edge c4d841c24cbc14026))).get 20 0 10 (by decide) (by decide)

theorem c2699df151e49b6a5 : Universal (edge c062225fe40525b2a) 20 :=
  combine_pieces c062225fe40525b2a c4d841c24cbc14026 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 6 (by exact @c0d69ddad96d03536) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cddaedd81bea156dc : Rule (edge c5d1e8f58dafbe77e) :=
  labelled_rule c5d1e8f58dafbe77e c506505ea77394bb5 c062225fe40525b2a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c2699df151e49b6a5) (by decide) (by decide)

theorem cb05b0785259a1d41 : Universal (edge c5d1e8f58dafbe77e) 33 :=
  ScoreSeed.by_scores ([c5e335ebba48e3075, cddaedd81bea156dc] : List (Rule (edge c5d1e8f58dafbe77e))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c5d1e8f58dafbe77e) (E:=edge cd610ee590690d8b0) (by decide) c2957be5718c703e1 (by decide))

theorem s97r0t2 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 0 2) 33 :=
  SingleCatalog.placed _ c5d1e8f58dafbe77e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb05b0785259a1d41) (by decide)

theorem c9d8078a4de15e5b0 : Universal (edge ceef6cde7fee7c111) 21 :=
  combine_pieces ceef6cde7fee7c111 ce3f9bac61ab73c7b c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @c51b5099c1a461c88) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c9149f1d384586883 : Rule (edge c7284821950865236) :=
  labelled_rule c7284821950865236 c4038fb9b25c265fd ceef6cde7fee7c111 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 3]).get
    4 21 (by exact @cc08c759421f57f75) (by exact @c9d8078a4de15e5b0) (by decide) (by decide)

theorem c88dc79fee5515ec5 : Universal (edge c7284821950865236) 35 :=
  ScoreSeed.by_scores ([c5372dd2b8671b650, c14a52e13e3015fca, c9149f1d384586883] : List (Rule (edge c7284821950865236))).get 35 15 20 (by decide) (PortOrder.turn_middle (D:=edge c7284821950865236) (E:=edge c9dc83831fce0ce4a) (by decide) cadd76e8b848eac36 (by decide))

theorem s97r1t2 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true 1 2) 35 :=
  SingleCatalog.placed _ c7284821950865236 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c88dc79fee5515ec5) (by decide)

theorem s97proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true r t)
    (29+2*r+2*t+s97cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c056098cd0ff0f048) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s97cost r t)
  unfold s97cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s97r1t2 R ht
  exact s97tail r t _ (by omega) (by omega) R ht

noncomputable def s97 : SingleCatalog.Site :=
  ⟨"c16-313771315",c056098cd0ff0f048,3,true,s97cost,0,s97cap,fun r t => by exact @s97proved r t⟩

theorem s98tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s98coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c056098cd0ff0f048)) (p:=7) (edge ce3f9bac61ab73c7b) {2} 3 ⟨s98labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge ce3f9bac61ab73c7b) {2} (by exact @c51b5099c1a461c88)
    (by omega) (by decide) (fun h => by exact @s98pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s98r0t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 0 0) 29 :=
  SingleCatalog.placed _ c056098cd0ff0f048 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c444c9a0ddfcbef1a) (by decide)

theorem s98r2t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 2 0) 33 :=
  SingleCatalog.placed _ ca0135462ff8a0f3c (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4a1f12c210837b14) (by decide)

theorem s98r3t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 3 0) 35 :=
  SingleCatalog.placed _ cfda74c15440ffff3 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cb5ba649fbc566c26) (by decide)

theorem s98r4t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 4 0) 37 :=
  SingleCatalog.placed _ c5a60a7088013fbff (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cdf8f30ee1cfe834d) (by decide)

theorem s98r5t0 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 5 0) 39 :=
  SingleCatalog.placed _ cbe1623cbd01f8912 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd9e70a9673335ddb) (by decide)

theorem s98r0t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 0 1) 31 :=
  SingleCatalog.placed _ c4f09fed343013402 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ca48af7f2a928d900) (by decide)

theorem s98r1t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 1 1) 33 :=
  SingleCatalog.placed _ cf21daef03f6fc13a (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c258a7aaa1930b608) (by decide)

theorem s98r2t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 2 1) 35 :=
  SingleCatalog.placed _ ce3be0f5e05f280da (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca68ac751bfa7e9f7) (by decide)

theorem s98r3t1 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 3 1) 37 :=
  SingleCatalog.placed _ c599a3809170943c0 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c6a9ad5332f5d2de4) (by decide)

theorem s98r0t2 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 0 2) 33 :=
  SingleCatalog.placed _ c5d1e8f58dafbe77e (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb05b0785259a1d41) (by decide)

theorem s98r1t2 : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true 1 2) 35 :=
  SingleCatalog.placed _ c7284821950865236 (Sum.elim (Sum.elim ([0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c88dc79fee5515ec5) (by decide)

theorem s98proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true r t)
    (29+2*r+2*t+s98cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c056098cd0ff0f048) 7 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s98cost r t)
  unfold s98cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s98r1t2 R ht
  exact s98tail r t _ (by omega) (by omega) R ht

noncomputable def s98 : SingleCatalog.Site :=
  ⟨"c16-313771315",c056098cd0ff0f048,7,true,s98cost,0,s98cap,fun r t => by exact @s98proved r t⟩

theorem s99pruned (j e : ℕ) (small : 12+j<22) (enough : s99coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c9ad4a177f8f2fad2) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc229dd37c44c6120 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c3288660d199850b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7d67eba4a3b8f32b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cbda331a70f521c12) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cde422ba49201fbb9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c2d3bc3313afd9cd3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49d9e6a185c8eab4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c54e8b4fcd6db4e42) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c513b54f0c2fc709d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c19beab9131f468f9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5d9162a1108f83d2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c76abfa958e085ec4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c831a8d0c3977a215 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ced1452ccf60c798f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c25c3d2517b95bb37 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c28670bb50550630a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca09621666114eb86 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5f975c8cf2c42f22) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce7cde7f05c98c434 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c337cbd9a26a87ac3) (by omega)

theorem s99tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s99coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cdd45e568a6628890)) (p:=7) (edge c9ad4a177f8f2fad2) {1} 3 ⟨s99labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c9ad4a177f8f2fad2) {1} (by exact @c8d4eac271f14f9b5)
    (by omega) (by decide) (fun h => by exact @s99pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cd79b8bb85fd38169 : Universal (edge cdd45e568a6628890) 29 :=
  ScoreSeed.by_scores ([cd3fcbe4b42ce523d, c4acc2ce492f02346] : List (Rule (edge cdd45e568a6628890))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge cdd45e568a6628890) (E:=edge c3f4aaab829da4819) (by decide) cb7046055014ebdcd (by decide))

theorem s99r0t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 0 0) 29 :=
  SingleCatalog.placed _ cdd45e568a6628890 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cd79b8bb85fd38169) (by decide)

def ce0f05d73d87feb00 : Rule (edge ce2e6e4157e4428ec) :=
  labelled_rule ce2e6e4157e4428ec c506505ea77394bb5 c6be0be6fd3a98dd5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c306876ee09de6fc6) (by decide) (by decide)

theorem c8f5b23bc437e7e6e : Universal (edge ce2e6e4157e4428ec) 31 :=
  ScoreSeed.by_scores ([ce0f05d73d87feb00, cd8146f05909edf5b] : List (Rule (edge ce2e6e4157e4428ec))).get 31 12 18 (by decide) (PortOrder.turn_middle (D:=edge ce2e6e4157e4428ec) (E:=edge cf0a51ee7b57d8467) (by decide) cc6a68ed1c315a366 (by decide))

theorem s99r1t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 1 0) 31 :=
  SingleCatalog.placed _ ce2e6e4157e4428ec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8f5b23bc437e7e6e) (by decide)

def ce034b4b73683a249 : Rule (edge cca45465eaa97599d) :=
  labelled_rule cca45465eaa97599d c506505ea77394bb5 c4316151a2275fd65 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5286b5fbd43c558c) (by decide) (by decide)

theorem c972b1816b0dfb4f1 : Universal (edge cca45465eaa97599d) 33 :=
  ScoreSeed.by_scores ([ce034b4b73683a249, cdc440fe9c76f22a4] : List (Rule (edge cca45465eaa97599d))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge cca45465eaa97599d) (E:=edge caef3fc48d4366d91) (by decide) cd0b82308c4533683 (by decide))

theorem s99r2t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 2 0) 33 :=
  SingleCatalog.placed _ cca45465eaa97599d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c972b1816b0dfb4f1) (by decide)

theorem c69c51b753bdcc34c : Universal (edge cc10e629f7a8aa14c) 21 :=
  combine_pieces cc10e629f7a8aa14c ce1ed188c6652623d ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12]).get
    20 8 (by exact @c76b0bd04fc5fa27f) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c7dd22a303e6565db : Rule (edge c579ba573a03654a6) :=
  labelled_rule c579ba573a03654a6 c506505ea77394bb5 cc10e629f7a8aa14c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c69c51b753bdcc34c) (by decide) (by decide)

theorem c531d93218f0ebca1 : Universal (edge c579ba573a03654a6) 36 :=
  ScoreSeed.by_scores ([c7dd22a303e6565db, c27d1046e206bb092] : List (Rule (edge c579ba573a03654a6))).get 36 15 20 (by decide) c14e4149ebc118a2f

theorem s99r3t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 3 0) 36 :=
  SingleCatalog.placed _ c579ba573a03654a6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c531d93218f0ebca1) (by decide)

theorem c036fae4eb67c95a8 : Universal (edge cb6f50941d1fe69a4) 22 :=
  by_window ([cae37b04c416ac27a, c924a6453e4c9b76c] : List (Rule (edge cb6f50941d1fe69a4))).get 22 0 10 (by decide) (by decide)

theorem c517c08526c4e9d5f : Universal (edge c30a3bac97590e60f) 22 :=
  combine_pieces c30a3bac97590e60f cb6f50941d1fe69a4 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 8 (by exact @c036fae4eb67c95a8) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def ca077e146cf157991 : Rule (edge ca7ce1ed9074c2f0b) :=
  labelled_rule ca7ce1ed9074c2f0b c506505ea77394bb5 c30a3bac97590e60f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c517c08526c4e9d5f) (by decide) (by decide)

theorem ce5f3d201e12c668a : Universal (edge ca7ce1ed9074c2f0b) 38 :=
  ScoreSeed.by_scores ([ca077e146cf157991, c0d46e54e54ad3280] : List (Rule (edge ca7ce1ed9074c2f0b))).get 38 16 21 (by decide) c9c75d31c4eda432b

theorem s99r4t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 4 0) 38 :=
  SingleCatalog.placed _ ca7ce1ed9074c2f0b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce5f3d201e12c668a) (by decide)

theorem ca59bf0882ca6d481 : Universal (edge ca81650cf53d2f284) 25 :=
  combine_pieces ca81650cf53d2f284 cfa72af6dd10b3bcd ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 8 (by exact @ca9edfb71f8de4e5d) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c6e9d450efe2be17d : Rule (edge c2983d735961a2445) :=
  labelled_rule c2983d735961a2445 c506505ea77394bb5 ca81650cf53d2f284 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @ca59bf0882ca6d481) (by decide) (by decide)

theorem cb71d9f6c232e041e : Universal (edge c2983d735961a2445) 39 :=
  ScoreSeed.by_scores ([c1edbc762c7dab78c, c6e9d450efe2be17d, cdcf655484ef67b28] : List (Rule (edge c2983d735961a2445))).get 39 16 21 (by decide) (PortOrder.turn_middle (D:=edge c2983d735961a2445) (E:=edge c73be6175b6a32108) (by decide) c2905d35088895d59 (by decide))

theorem s99r5t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 5 0) 39 :=
  SingleCatalog.placed _ c2983d735961a2445 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb71d9f6c232e041e) (by decide)

theorem c1cf0c1e2d2d2a5cf : Universal (edge ce3a08f51cacb0808) 28 :=
  combine_pieces ce3a08f51cacb0808 cef8fb465ea6508e7 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 8 (by exact @cb39d2b7fd4a64154) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c902262618159ce59 : Rule (edge cd00582c0e7d4620c) :=
  labelled_rule cd00582c0e7d4620c c506505ea77394bb5 ce3a08f51cacb0808 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c1cf0c1e2d2d2a5cf) (by decide) (by decide)

theorem ce8816208a08adf77 : Universal (edge cd00582c0e7d4620c) 41 :=
  ScoreSeed.by_scores ([cd92d1ddee84fd12b, c902262618159ce59, c9cd1307d34e75cfe] : List (Rule (edge cd00582c0e7d4620c))).get 41 17 21 (by decide) (PortOrder.turn_middle (D:=edge cd00582c0e7d4620c) (E:=edge cc35911f968070f91) (by decide) c0ef1c89263856b46 (by decide))

theorem s99r6t0 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 6 0) 41 :=
  SingleCatalog.placed _ cd00582c0e7d4620c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce8816208a08adf77) (by decide)

theorem c600b2ea65500d0f2 : Universal (edge cf29c91675795339f) 19 :=
  combine_pieces cf29c91675795339f c621f1b8dec3b6b66 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    17 8 (by exact @c9e76f141fc8457b3) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c93fa16ab95005d32 : Rule (edge c1dbea9024bd5feba) :=
  labelled_rule c1dbea9024bd5feba c506505ea77394bb5 cf29c91675795339f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c600b2ea65500d0f2) (by decide) (by decide)

theorem ce80f230c18b2b4e9 : Universal (edge c1dbea9024bd5feba) 31 :=
  ScoreSeed.by_scores ([c3a93656ad2d85c4a, c93fa16ab95005d32] : List (Rule (edge c1dbea9024bd5feba))).get 31 13 18 (by decide) cd8ca30966f2703b8

theorem s99r0t1 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 0 1) 31 :=
  SingleCatalog.placed _ c1dbea9024bd5feba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ce80f230c18b2b4e9) (by decide)

theorem c0f552c1030f93a37 : Universal (edge c932d6b29f8971db7) 20 :=
  combine_pieces c932d6b29f8971db7 c91d412125e110297 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 8 (by exact @c8dcb967d736ec01c) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def ca35dd7d422e8771a : Rule (edge c0883da00d786cf08) :=
  labelled_rule c0883da00d786cf08 c506505ea77394bb5 c932d6b29f8971db7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c0f552c1030f93a37) (by decide) (by decide)

theorem cc2b9222cea5078d9 : Universal (edge c0883da00d786cf08) 33 :=
  ScoreSeed.by_scores ([ca35dd7d422e8771a, c8cbcefd26a92ee92] : List (Rule (edge c0883da00d786cf08))).get 33 13 19 (by decide) cec724d7a894be203

theorem s99r1t1 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 1 1) 33 :=
  SingleCatalog.placed _ c0883da00d786cf08 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc2b9222cea5078d9) (by decide)

theorem c703a1873a2739bf6 : Universal (edge c7abd00ee01d33cd7) 24 :=
  combine_pieces c7abd00ee01d33cd7 cce6366031d6bca25 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 8 (by exact @cf668a298958703a8) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def cd673dfb5328bcdae : Rule (edge c58e4b881923a3c0f) :=
  labelled_rule c58e4b881923a3c0f c506505ea77394bb5 c7abd00ee01d33cd7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c703a1873a2739bf6) (by decide) (by decide)

theorem caeb428e31331f53f : Universal (edge c58e4b881923a3c0f) 39 :=
  ScoreSeed.by_scores ([cd08abc20c561df02, cd673dfb5328bcdae, c20fb23ae5d3cc904] : List (Rule (edge c58e4b881923a3c0f))).get 39 16 21 (by decide) ca2f412f03d3b586b

theorem s99r4t1 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 4 1) 39 :=
  SingleCatalog.placed _ c58e4b881923a3c0f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @caeb428e31331f53f) (by decide)

theorem s99r0t3 : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true 0 3) 35 :=
  SingleCatalog.placed _ cc4a61bbe4ebe3eb4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cc1ab615564f17299) (by decide)

theorem s99proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cdd45e568a6628890) 7 true r t)
    (29+2*r+2*t+s99cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cdd45e568a6628890) 7 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s99cost r t)
  unfold s99cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r1t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s99r0t3 R ht
  exact s99tail r t _ (by omega) (by omega) R ht

noncomputable def s99 : SingleCatalog.Site :=
  ⟨"c16-314688476",cdd45e568a6628890,7,true,s99cost,1,s99cap,fun r t => by exact @s99proved r t⟩

theorem c81b4ff59b7a8d299 : Universal (edge c367f16fffa4e5c89) 21 :=
  LeafCertificates.relabel c367f16fffa4e5c89 ce3f9bac61ab73c7b ([1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6]).get false (by decide) (by decide) (by exact @c51b5099c1a461c88) (by decide)

theorem s100tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s100coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c5b05524c1d26c663)) (p:=7) (edge c367f16fffa4e5c89) {1} 3 ⟨s100labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c367f16fffa4e5c89) {1} (by exact @c81b4ff59b7a8d299)
    (by omega) (by decide) (fun h => by exact @s100pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c09b3fa6c7086b34f : Universal (edge c5b05524c1d26c663) 29 :=
  ScoreSeed.by_scores ([cc04f287ccdfad92c, c52c1fc40dbb35f55] : List (Rule (edge c5b05524c1d26c663))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge c5b05524c1d26c663) (E:=edge c2146fb5ff48a2774) (by decide) c5cb7ef991ac3904a (by decide))

theorem s100r0t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 0 0) 29 :=
  SingleCatalog.placed _ c5b05524c1d26c663 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c09b3fa6c7086b34f) (by decide)

def c79d12b92dd16c1d3 : Rule (edge c355c736764a084b3) :=
  labelled_rule c355c736764a084b3 c506505ea77394bb5 c9c581db735729784 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7be6f24834f9eb8c) (by decide) (by decide)

theorem cb20aae681e68ebf5 : Universal (edge c355c736764a084b3) 31 :=
  ScoreSeed.by_scores ([c79d12b92dd16c1d3, c01df4dc67607e2a7] : List (Rule (edge c355c736764a084b3))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge c355c736764a084b3) (E:=edge c4092b3b44cbb94ef) (by decide) c19f5fca80705c754 (by decide))

theorem s100r1t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 1 0) 31 :=
  SingleCatalog.placed _ c355c736764a084b3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cb20aae681e68ebf5) (by decide)

def c0cb2140ac080aba7 : Rule (edge c8519067c82d8b251) :=
  labelled_rule c8519067c82d8b251 c506505ea77394bb5 c960cbdab19bca88e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c37b5fd47f6b2d64f) (by decide) (by decide)

theorem cb42465966ebe569c : Universal (edge c8519067c82d8b251) 33 :=
  ScoreSeed.by_scores ([c088faf257046f166, c0cb2140ac080aba7] : List (Rule (edge c8519067c82d8b251))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c8519067c82d8b251) (E:=edge c477c3310f8611311) (by decide) c85faf2a1891f9d65 (by decide))

theorem s100r2t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 2 0) 33 :=
  SingleCatalog.placed _ c8519067c82d8b251 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb42465966ebe569c) (by decide)

theorem c79ae9368c8839afc : Universal (edge c220de9aa0323a939) 20 :=
  combine_pieces c220de9aa0323a939 ce1ed188c6652623d c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12]).get
    20 7 (by exact @c76b0bd04fc5fa27f) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c289f45a1ee216618 : Rule (edge cb01f793886db11b3) :=
  labelled_rule cb01f793886db11b3 c506505ea77394bb5 c220de9aa0323a939 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c79ae9368c8839afc) (by decide) (by decide)

theorem c6f3e4e330b523dd1 : Universal (edge cb01f793886db11b3) 35 :=
  ScoreSeed.by_scores ([c289f45a1ee216618, c6c29f9876c062738] : List (Rule (edge cb01f793886db11b3))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge cb01f793886db11b3) (E:=edge c79fb0709fef746ce) (by decide) c79dfa7a70fa6c455 (by decide))

theorem s100r3t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 3 0) 35 :=
  SingleCatalog.placed _ cb01f793886db11b3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c6f3e4e330b523dd1) (by decide)

theorem c0edb0d2c120191d8 : Universal (edge c4e35c5ff46d358e7) 22 :=
  combine_pieces c4e35c5ff46d358e7 cb6f50941d1fe69a4 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 7 (by exact @c036fae4eb67c95a8) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def cca34f451d2117933 : Rule (edge c3164088d1a7bebd2) :=
  labelled_rule c3164088d1a7bebd2 c506505ea77394bb5 c4e35c5ff46d358e7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c0edb0d2c120191d8) (by decide) (by decide)

def c42ccf5b82facf8b8 : Rule (edge c3164088d1a7bebd2) :=
  labelled_rule c3164088d1a7bebd2 c8fc51f7eb37c7936 c367f16fffa4e5c89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 21 (by exact @c9a42a21c55c730d0) (by exact @c81b4ff59b7a8d299) (by decide) (by decide)

theorem c2705b82c824e9981 : Universal (edge c3164088d1a7bebd2) 37 :=
  ScoreSeed.by_scores ([ccd3e878be4763dd6, cca34f451d2117933, c42ccf5b82facf8b8] : List (Rule (edge c3164088d1a7bebd2))).get 37 16 20 (by decide) (PortOrder.turn_middle (D:=edge c3164088d1a7bebd2) (E:=edge c3edf777664cf99bb) (by decide) c590e09870a253059 (by decide))

theorem s100r4t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 4 0) 37 :=
  SingleCatalog.placed _ c3164088d1a7bebd2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2705b82c824e9981) (by decide)

theorem cffc1476c6148bf7c : Universal (edge c0cc97c685cded098) 25 :=
  combine_pieces c0cc97c685cded098 cfa72af6dd10b3bcd c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 7 (by exact @ca9edfb71f8de4e5d) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def cf67d6897e35bbdfb : Rule (edge c1a974eecec36aabc) :=
  labelled_rule c1a974eecec36aabc c506505ea77394bb5 c0cc97c685cded098 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cffc1476c6148bf7c) (by decide) (by decide)

def c2f4e3aebb2ab2b1a : Rule (edge c1a974eecec36aabc) :=
  labelled_rule c1a974eecec36aabc c0ac2352b3caf5ecb c367f16fffa4e5c89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 21 (by exact @ca55cf2462b51fe6b) (by exact @c81b4ff59b7a8d299) (by decide) (by decide)

theorem c8e3c4ac869188381 : Universal (edge c1a974eecec36aabc) 39 :=
  ScoreSeed.by_scores ([cc98c563082822f5c, cf67d6897e35bbdfb, c2f4e3aebb2ab2b1a] : List (Rule (edge c1a974eecec36aabc))).get 39 17 20 (by decide) (PortOrder.turn_middle (D:=edge c1a974eecec36aabc) (E:=edge cea4d7b054e34dc87) (by decide) c46afc618b349d969 (by decide))

theorem s100r5t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 5 0) 39 :=
  SingleCatalog.placed _ c1a974eecec36aabc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8e3c4ac869188381) (by decide)

theorem c0b2109ac1b61da80 : Universal (edge cfdd43c8993b06425) 18 :=
  combine_pieces cfdd43c8993b06425 c621f1b8dec3b6b66 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    17 7 (by exact @c9e76f141fc8457b3) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c6ed838fb2d7e818c : Rule (edge ca6848d72a62048db) :=
  labelled_rule ca6848d72a62048db c506505ea77394bb5 cfdd43c8993b06425 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c0b2109ac1b61da80) (by decide) (by decide)

theorem c2a252b9b1d596e58 : Universal (edge ca6848d72a62048db) 31 :=
  ScoreSeed.by_scores ([c6ed838fb2d7e818c, c53beaef94f4a6f35] : List (Rule (edge ca6848d72a62048db))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge ca6848d72a62048db) (E:=edge c705f3bff59c20c0d) (by decide) cb8494c2c9a79892d (by decide))

theorem s100r0t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 0 1) 31 :=
  SingleCatalog.placed _ ca6848d72a62048db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c2a252b9b1d596e58) (by decide)

theorem c56c54cf4382d4977 : Universal (edge c806286ebe790a40f) 19 :=
  combine_pieces c806286ebe790a40f c91d412125e110297 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 7 (by exact @c8dcb967d736ec01c) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c016a68d6003e8b34 : Rule (edge c4dc2242d4ed5925b) :=
  labelled_rule c4dc2242d4ed5925b c506505ea77394bb5 c806286ebe790a40f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c56c54cf4382d4977) (by decide) (by decide)

theorem c5aee8d7c19ce278d : Universal (edge c4dc2242d4ed5925b) 33 :=
  ScoreSeed.by_scores ([c016a68d6003e8b34, c08b3bcc07515f4ae] : List (Rule (edge c4dc2242d4ed5925b))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c4dc2242d4ed5925b) (E:=edge c3820dc8fab60d906) (by decide) c2b48f190b19dc8f1 (by decide))

theorem s100r1t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 1 1) 33 :=
  SingleCatalog.placed _ c4dc2242d4ed5925b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5aee8d7c19ce278d) (by decide)

theorem cc24bac2ef90f0fca : Universal (edge c225729601ed7c760) 35 :=
  ScoreSeed.by_scores ([c162d643563ebe49b, cc5873ba43688aea8] : List (Rule (edge c225729601ed7c760))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c225729601ed7c760) (E:=edge c6883dc337259217e) (by decide) ca57b7062df68c4f2 (by decide))

theorem s100r2t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 2 1) 35 :=
  SingleCatalog.placed _ c225729601ed7c760 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cc24bac2ef90f0fca) (by decide)

theorem ccab8b14ff622f708 : Universal (edge c6267d2f7d4c90155) 21 :=
  by_window ([cd835a770827ac33d, cf177187d7d3b4769] : List (Rule (edge c6267d2f7d4c90155))).get 21 0 10 (by decide) (by decide)

theorem c6d3edb1db818438c : Universal (edge c5be8460694a93676) 21 :=
  combine_pieces c5be8460694a93676 c6267d2f7d4c90155 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 7 (by exact @ccab8b14ff622f708) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c80c55f7fd6a8c6e3 : Rule (edge ccfb21394571e6ccc) :=
  labelled_rule ccfb21394571e6ccc c506505ea77394bb5 c5be8460694a93676 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c6d3edb1db818438c) (by decide) (by decide)

theorem c0bffe64d8990e0f5 : Universal (edge ccfb21394571e6ccc) 37 :=
  ScoreSeed.by_scores ([c80c55f7fd6a8c6e3, c20e042317cdc69bc] : List (Rule (edge ccfb21394571e6ccc))).get 37 16 20 (by decide) (PortOrder.turn_middle (D:=edge ccfb21394571e6ccc) (E:=edge c687b7b6f004aff85) (by decide) cb96737e11a99be29 (by decide))

theorem s100r3t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 3 1) 37 :=
  SingleCatalog.placed _ ccfb21394571e6ccc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c0bffe64d8990e0f5) (by decide)

theorem cae4360ba822cb01d : Universal (edge cd9c910ab0fbf9d2a) 19 :=
  combine_pieces cd9c910ab0fbf9d2a ca7164b7eb6d84c41 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 7 (by exact @c7dba6217607bb3f7) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c667f646ece7d7d50 : Rule (edge cf1959b55a15bbc8c) :=
  labelled_rule cf1959b55a15bbc8c c506505ea77394bb5 cd9c910ab0fbf9d2a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cae4360ba822cb01d) (by decide) (by decide)

theorem c5bcb243fe80e4555 : Universal (edge cf1959b55a15bbc8c) 33 :=
  PortOrder.by_crossing ([c667f646ece7d7d50] : List (Rule (edge cf1959b55a15bbc8c))).get ([ce8663f2f6e0a7c67, cd6c72e1e597f8bd8] : List (PortOrder.Rule (edge cf1959b55a15bbc8c))).get 33 16 (by decide) (by decide) (by decide)

theorem s100r0t2 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true 0 2) 33 :=
  SingleCatalog.placed _ cf1959b55a15bbc8c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5bcb243fe80e4555) (by decide)

theorem s100proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true r t)
    (29+2*r+2*t+s100cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c5b05524c1d26c663) 7 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s100cost r t)
  unfold s100cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s100r1t2 R ht
  exact s100tail r t _ (by omega) (by omega) R ht

noncomputable def s100 : SingleCatalog.Site :=
  ⟨"c16-314688479",c5b05524c1d26c663,7,true,s100cost,0,s100cap,fun r t => by exact @s100proved r t⟩

theorem c4d302b8f7ce2037b : Universal (edge c6b9ec7740ba60f85) 28 :=
  ScoreSeed.by_scores ([c8aad5217dadf75b8, c8288293f7f62b224] : List (Rule (edge c6b9ec7740ba60f85))).get 28 12 15 (by decide) c3f38686c70ba8ba2

theorem c68ccaf57b11087af : Universal (edge cd8e5898e095972c1) 30 :=
  LeafCertificates.relabel cd8e5898e095972c1 cdd45e568a6628890 ([12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15]).get false (by decide) (by decide) (by exact @cd79b8bb85fd38169) (by decide)

def cbee7af8224daf2f1 : Rule (edge c63e595a10360995f) :=
  labelled_rule c63e595a10360995f c506505ea77394bb5 c111465d69408e40c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c65b59d31f4913c72) (by decide) (by decide)

theorem c12c5b9c2df454578 : Universal (edge c63e595a10360995f) 32 :=
  ScoreSeed.by_scores ([c798aceb5d190da3b, cbee7af8224daf2f1] : List (Rule (edge c63e595a10360995f))).get 32 14 19 (by decide) cb8453a5bf21caf2c

def c7026f551c2432c44 : Rule (edge c616c4a6685d55cca) :=
  labelled_rule c616c4a6685d55cca c506505ea77394bb5 c3cbff92faff2294c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c0a3ad5b4ffcaacea) (by decide) (by decide)

theorem cc7bb474acde4ca0f : Universal (edge c616c4a6685d55cca) 34 :=
  ScoreSeed.by_scores ([cf0caea0a409b04d7, c7026f551c2432c44] : List (Rule (edge c616c4a6685d55cca))).get 34 15 19 (by decide) c674c7d1c3b6d5b75

def ca3d1a03139a27bf9 : Rule (edge c78488a329b20a5cb) :=
  labelled_rule c78488a329b20a5cb c506505ea77394bb5 c534333d547ec894f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c7df3379c1d5d2e04) (by decide) (by decide)

theorem ccdca122e907ad136 : Universal (edge c78488a329b20a5cb) 36 :=
  ScoreSeed.by_scores ([ca3d1a03139a27bf9, c99e4e09695f73b52] : List (Rule (edge c78488a329b20a5cb))).get 36 16 19 (by decide) cf59d2ae9ebaca06e

def cc9de07e7f4b079cf : Rule (edge c6a3aa3cfc9838a58) :=
  labelled_rule c6a3aa3cfc9838a58 c506505ea77394bb5 c33263925683259c4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1b88c20c7aca81b4) (by decide) (by decide)

theorem c2eae5b0f1d813165 : Universal (edge c6a3aa3cfc9838a58) 38 :=
  PortOrder.by_crossing ([cc9de07e7f4b079cf] : List (Rule (edge c6a3aa3cfc9838a58))).get ([cf8799478370cba28] : List (PortOrder.Rule (edge c6a3aa3cfc9838a58))).get 38 19 (by decide) (by decide) (by decide)

theorem s101pruned (j e : ℕ) (small : 12+j<20) (enough : s101coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c18c7ad42125f47b1) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6614460aec0e55fa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c4e787faccf20d514) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a80169343902394 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c7245c944757a9dfc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6b9ec7740ba60f85 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4d302b8f7ce2037b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd8e5898e095972c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c68ccaf57b11087af) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c63e595a10360995f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c12c5b9c2df454578) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c616c4a6685d55cca (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cc7bb474acde4ca0f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c78488a329b20a5cb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ccdca122e907ad136) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6a3aa3cfc9838a58 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2eae5b0f1d813165) (by omega)

theorem s101tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s101coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c5b05524c1d26c663)) (p:=12) (edge c18c7ad42125f47b1) {11} 3 ⟨s101labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c18c7ad42125f47b1) {11} (by exact @c350e10eb3aeec71c)
    (by omega) (by decide) (fun h => by exact @s101pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s101r0t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c5b05524c1d26c663 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c09b3fa6c7086b34f) (by decide)

theorem c25089b2772791071 : Universal (edge c61530645729ee842) 31 :=
  ScoreSeed.by_scores ([c27e87d62bbe499f4, ccb0d60bd0fbf9f1c] : List (Rule (edge c61530645729ee842))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c61530645729ee842) (E:=edge c1345238e9a12f6d7) (by decide) cdd1c816336429beb (by decide))

theorem s101r1t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c61530645729ee842 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c25089b2772791071) (by decide)

theorem c3b8253487c0b2240 : Universal (edge cc5097b684cf85516) 33 :=
  ScoreSeed.by_scores ([cc378739a7da5d05a, caa47ca8c8c0b5207, cfdd1f32e1c250670] : List (Rule (edge cc5097b684cf85516))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge cc5097b684cf85516) (E:=edge ccd64883e06e4cd9d) (by decide) c0f15da7543eba733 (by decide))

theorem s101r2t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cc5097b684cf85516 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c3b8253487c0b2240) (by decide)

theorem c2a06454ccd0e041f : Universal (edge cd105d2f0d67344b6) 35 :=
  ScoreSeed.by_scores ([cf220cdf353d01011, c6cc05d00482724a5, c44262cec933ad923] : List (Rule (edge cd105d2f0d67344b6))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge cd105d2f0d67344b6) (E:=edge c94c5c03693afae67) (by decide) c08a3799a22b68b8b (by decide))

theorem s101r3t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cd105d2f0d67344b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2a06454ccd0e041f) (by decide)

def c817c53422cebe067 : Rule (edge cb6566ede6fc7bce6) :=
  labelled_rule cb6566ede6fc7bce6 ca19b96383d665791 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c0d1da6526da9ddaa) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4e886d23ae184b8a : Universal (edge cb6566ede6fc7bce6) 37 :=
  ScoreSeed.by_scores ([c817c53422cebe067, c3afdc3ced29c8bd4, cb5ba5ab813fe5e2a] : List (Rule (edge cb6566ede6fc7bce6))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge cb6566ede6fc7bce6) (E:=edge ce399941928054f9d) (by decide) c0fa5f0715fa9a2bd (by decide))

theorem s101r4t0 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cb6566ede6fc7bce6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4e886d23ae184b8a) (by decide)

def cb1a77c057f353cc7 : Rule (edge c86957d7c26c1d509) :=
  labelled_rule c86957d7c26c1d509 c506505ea77394bb5 c6f780e46b019a216 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c1a6a2ce5472de078) (by decide) (by decide)

theorem c4435fac54de6dda0 : Universal (edge c86957d7c26c1d509) 31 :=
  ScoreSeed.by_scores ([c945e51cb72bf6b86, cb1a77c057f353cc7] : List (Rule (edge c86957d7c26c1d509))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge c86957d7c26c1d509) (E:=edge c533a231a5c9d6f21) (by decide) c8ed8104be0e3df9d (by decide))

theorem s101r0t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c86957d7c26c1d509 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c4435fac54de6dda0) (by decide)

def cb2db9229efd83b70 : Rule (edge c4ea05c613a3659b7) :=
  labelled_rule c4ea05c613a3659b7 c4038fb9b25c265fd c532375658826a401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @cebf76f5bd5381290) (by decide) (by decide)

theorem c1857f7c95c2fb611 : Universal (edge c4ea05c613a3659b7) 33 :=
  ScoreSeed.by_scores ([cc3f5fcc2339cf835, c875dc79b0d6ed234, cb2db9229efd83b70] : List (Rule (edge c4ea05c613a3659b7))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c4ea05c613a3659b7) (E:=edge c464befcaa648b593) (by decide) cffe9baa5bcd9fa40 (by decide))

theorem s101r1t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c4ea05c613a3659b7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c1857f7c95c2fb611) (by decide)

def cc5716ca404a43d97 : Rule (edge c4e560e0c6bf2d824) :=
  labelled_rule c4e560e0c6bf2d824 c23c160a343dda29e c532375658826a401 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cebf76f5bd5381290) (by decide) (by decide)

theorem c5a3a866f714c9d7f : Universal (edge c4e560e0c6bf2d824) 35 :=
  ScoreSeed.by_scores ([c68a852cc051577f2, c40857c05c3f80083, cc5716ca404a43d97] : List (Rule (edge c4e560e0c6bf2d824))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c4e560e0c6bf2d824) (E:=edge c96736e8a26192d20) (by decide) c21271efc4f4880a2 (by decide))

theorem s101r2t1 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c4e560e0c6bf2d824 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c5a3a866f714c9d7f) (by decide)

def c2c69729468d570f7 : Rule (edge c8318aee4427d94f3) :=
  labelled_rule c8318aee4427d94f3 c333a878e83ea8d96 c775dbf312ee2f173 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @ceec850cd9e7d64c3) (by decide) (by decide)

theorem cb1a5ea1cb2c75d27 : Universal (edge c8318aee4427d94f3) 33 :=
  ScoreSeed.by_scores ([c0446c9fe213047cd, c67859c0512e67856, c2c69729468d570f7] : List (Rule (edge c8318aee4427d94f3))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c8318aee4427d94f3) (E:=edge cdc7f466391954eb2) (by decide) c45f4590efa94bb53 (by decide))

theorem s101r0t2 : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c8318aee4427d94f3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb1a5ea1cb2c75d27) (by decide)

theorem s101proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true r t)
    (29+2*r+2*t+s101cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c5b05524c1d26c663) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s101cost r t)
  unfold s101cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s101r0t2 R ht
  exact s101tail r t _ (by omega) (by omega) R ht

noncomputable def s101 : SingleCatalog.Site :=
  ⟨"c16-314688479",c5b05524c1d26c663,12,true,s101cost,0,s101cap,fun r t => by exact @s101proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x07
import Sumner_SingleLayer04x09
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer06x04
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s16tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s16coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c733d430da75a704e)) (p:=6) (edge cadcae52664f8a659) {1} 3 ⟨s16labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cadcae52664f8a659) {1} (by exact @c7a3775300fa9f25a)
    (by omega) (by decide) (fun h => by exact @s16pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s16proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c733d430da75a704e) 6 true r t)
    (29+2*r+2*t+s16cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c733d430da75a704e) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s16cost r t)
  unfold s16cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s16r0t2 R ht
  exact s16tail r t _ (by omega) (by omega) R ht

noncomputable def s16 : SingleCatalog.Site :=
  ⟨"c16-028560468",c733d430da75a704e,6,true,s16cost,0,s16cap,fun r t => by exact @s16proved r t⟩

theorem cdce4ab3722073cb1 : Universal (edge c1aca5d5aabaf93e1) 30 :=
  PortOrder.by_crossing ([c0a00eec0b04a4154, c0c71b794cfa15e50] : List (Rule (edge c1aca5d5aabaf93e1))).get ([c647b0bf806771094] : List (PortOrder.Rule (edge c1aca5d5aabaf93e1))).get 30 15 (by decide) (by decide) (by decide)

theorem c49b6bab9bbfccd63 : Universal (edge c2553ae79e24016b7) 32 :=
  by_window ([c4f500a0df20ebd06, cd8dd5722a2f2b08c] : List (Rule (edge c2553ae79e24016b7))).get 32 0 16 (by decide) (by decide)

theorem c445973674ac60c69 : Universal (edge cf432c0997adeba48) 34 :=
  by_window ([c2a62a16d43ed0a5d, c5b697e5516b065bc] : List (Rule (edge cf432c0997adeba48))).get 34 0 16 (by decide) (by decide)

theorem c0d1ba02fa248daeb : Universal (edge c7038cf8026bbe264) 36 :=
  by_window ([c7b0e92e100d26524, cf4ca93cdaba2ca8e] : List (Rule (edge c7038cf8026bbe264))).get 36 0 16 (by decide) (by decide)

theorem c0a71ec8965b2ec60 : Universal (edge c40dc51d365748b56) 38 :=
  by_window ([c26d61356bf83d28d, c472ffcd4178a0ab3] : List (Rule (edge c40dc51d365748b56))).get 38 0 16 (by decide) (by decide)

theorem s69pruned (j e : ℕ) (small : 12+j<20) (enough : s69coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c249617d152dc9935) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1a7514671493f7ae (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cf671c993c8279869) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c67047de3d03fe05a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cd1bd734aadb5605d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0ecd0c755edcd326 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c41446823b9a49eb4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1aca5d5aabaf93e1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdce4ab3722073cb1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2553ae79e24016b7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c49b6bab9bbfccd63) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf432c0997adeba48 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c445973674ac60c69) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7038cf8026bbe264 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c0d1ba02fa248daeb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c40dc51d365748b56 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0a71ec8965b2ec60) (by omega)

theorem s69tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s69coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c1a16266e588232f2)) (p:=8) (edge c249617d152dc9935) {7} 3 ⟨s69labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c249617d152dc9935) {7} (by exact @c40769176dd42c804)
    (by omega) (by decide) (fun h => by exact @s69pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cff5f840090cbb297 : Universal (edge c8b72b29964ea57bf) 12 :=
  by_window ([ccd0022096f3acee6, c37e48782012b8ef9, cf6d4bcbcdf15d1de] : List (Rule (edge c8b72b29964ea57bf))).get 12 0 6 (by decide) (by decide)

def cba8e2ba7da20d053 : Rule (edge cb77a2d9fbea25e87) :=
  labelled_rule cb77a2d9fbea25e87 c506505ea77394bb5 c8b72b29964ea57bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cff5f840090cbb297) (by decide) (by decide)

theorem c9bcc8e5651b2ac5c : Universal (edge cb77a2d9fbea25e87) 16 :=
  by_window ([c9d321d98836ec91d, cba8e2ba7da20d053] : List (Rule (edge cb77a2d9fbea25e87))).get 16 0 8 (by decide) (by decide)

theorem c7c23d73b7db14808 : Universal (edge cc246f3a133d603c7) 17 :=
  combine_pieces cc246f3a133d603c7 cb77a2d9fbea25e87 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c9bcc8e5651b2ac5c) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c48d9f171a136af5b : Rule (edge c1a16266e588232f2) :=
  labelled_rule c1a16266e588232f2 c506505ea77394bb5 cc246f3a133d603c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7c23d73b7db14808) (by decide) (by decide)

theorem cb24c1089d47ef8dc : Universal (edge cabba2ad7930d3572) 16 :=
  by_window ([c8a4f239052b3e30b, c428a3bd005e2cb8a, c9d43a1738b547b34] : List (Rule (edge cabba2ad7930d3572))).get 16 0 8 (by decide) (by decide)

def c81bffbffe0108cdd : Rule (edge c1a16266e588232f2) :=
  labelled_rule c1a16266e588232f2 cabba2ad7930d3572 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @cb24c1089d47ef8dc) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c461813be12481149 : Universal (edge c1a16266e588232f2) 29 :=
  ScoreSeed.by_scores ([c7aee5146cbd4df59, c48d9f171a136af5b, ce950908b34bd5664, c81bffbffe0108cdd] : List (Rule (edge c1a16266e588232f2))).get 29 13 15 (by decide) (PortOrder.turn_middle (D:=edge c1a16266e588232f2) (E:=edge c2bd6ce216b736a10) (by decide) cb24ba672d786d8b4 (by decide))

theorem s69r0t0 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 0 0) 29 :=
  SingleCatalog.placed _ c1a16266e588232f2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c461813be12481149) (by decide)

theorem c08669983f2732ed4 : Universal (edge c185926d418f1c801) 16 :=
  by_window ([c173d79786d6694b8, ca850772067bf1086] : List (Rule (edge c185926d418f1c801))).get 16 0 8 (by decide) (by decide)

theorem cbc4818266694cf01 : Universal (edge c85d7e7294a589dc8) 18 :=
  combine_pieces c85d7e7294a589dc8 c185926d418f1c801 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c08669983f2732ed4) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c105821a4708c33bb : Rule (edge cad7f44327f132de0) :=
  labelled_rule cad7f44327f132de0 c506505ea77394bb5 c85d7e7294a589dc8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cbc4818266694cf01) (by decide) (by decide)

theorem cf1120988c5ba5f5c : Universal (edge cad7f44327f132de0) 31 :=
  PortOrder.by_crossing ([c105821a4708c33bb, cb57fb2989af1c764] : List (Rule (edge cad7f44327f132de0))).get ([c5051a3cd7324d24d] : List (PortOrder.Rule (edge cad7f44327f132de0))).get 31 15 (by decide) (by decide) (by decide)

theorem s69r1t0 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 1 0) 31 :=
  SingleCatalog.placed _ cad7f44327f132de0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cf1120988c5ba5f5c) (by decide)

theorem s69r2t0 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 2 0) 33 :=
  SingleCatalog.placed _ c910a152a2ea8c800 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c34829c4bb839ae6a) (by decide)

theorem s69r3t0 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 3 0) 35 :=
  SingleCatalog.placed _ c9e43037b593537ca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c845cf400698b2c9c) (by decide)

theorem c40ece878df3fb306 : Universal (edge c47a6479a80386d5f) 37 :=
  by_window ([c9705ded556f14ecc, c26829b63c2dd6ce0] : List (Rule (edge c47a6479a80386d5f))).get 37 14 0 (by decide) (by decide)

theorem s69r4t0 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 4 0) 37 :=
  SingleCatalog.placed _ c47a6479a80386d5f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c40ece878df3fb306) (by decide)

theorem c0a663b29edfd7403 : Universal (edge c527f608a0d684ac2) 16 :=
  by_window ([c58f445c86d7a2c60, c5c8b26cfddd3abe4] : List (Rule (edge c527f608a0d684ac2))).get 16 0 8 (by decide) (by decide)

theorem c45fa6d6013ace8a1 : Universal (edge c3400008a31ce0294) 18 :=
  combine_pieces c3400008a31ce0294 c527f608a0d684ac2 ca7041f2c8a3cbc40 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c0a663b29edfd7403) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c85932ca56a2e5819 : Rule (edge c41c801a7ed9ff620) :=
  labelled_rule c41c801a7ed9ff620 c506505ea77394bb5 c3400008a31ce0294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c45fa6d6013ace8a1) (by decide) (by decide)

theorem c77e7b067fce6e002 : Universal (edge c41c801a7ed9ff620) 31 :=
  PortOrder.by_crossing ([c85932ca56a2e5819, ce12a4417a804d612] : List (Rule (edge c41c801a7ed9ff620))).get ([cb83815bff4a087d6] : List (PortOrder.Rule (edge c41c801a7ed9ff620))).get 31 15 (by decide) (by decide) (by decide)

theorem s69r0t1 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 0 1) 31 :=
  SingleCatalog.placed _ c41c801a7ed9ff620 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c77e7b067fce6e002) (by decide)

theorem s69r1t1 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 1 1) 33 :=
  SingleCatalog.placed _ ca2ef3ebc1e74bbdb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c62736b63938a8ba5) (by decide)

theorem s69r2t1 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 2 1) 35 :=
  SingleCatalog.placed _ ca6460abbde872ff6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cbf7ad73ec6ebac4f) (by decide)

theorem s69r0t2 : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true 0 2) 33 :=
  SingleCatalog.placed _ cba8c5e65e247fc78 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4cece86813d16a81) (by decide)

theorem s69proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c1a16266e588232f2) 8 true r t)
    (29+2*r+2*t+s69cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c1a16266e588232f2) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s69cost r t)
  unfold s69cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s69r0t2 R ht
  exact s69tail r t _ (by omega) (by omega) R ht

noncomputable def s69 : SingleCatalog.Site :=
  ⟨"c16-206672754",c1a16266e588232f2,8,true,s69cost,0,s69cap,fun r t => by exact @s69proved r t⟩

def c7e7900d1b8cedc7b : Rule (edge cd09ff1aa5e051874) :=
  labelled_rule cd09ff1aa5e051874 c5be2fc4b776c640f c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c522cf1c74d00359f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c24d4d5728e3f3030 : Universal (edge cd09ff1aa5e051874) 30 :=
  ScoreSeed.by_scores ([c317ab062231dfa4f, c7e7900d1b8cedc7b] : List (Rule (edge cd09ff1aa5e051874))).get 30 13 16 (by decide) ccf82519afec8363a

theorem c13f1bb4517a0d631 : Universal (edge c93f309edc2b23d20) 32 :=
  ScoreSeed.by_scores ([ce6e6fb9924e870eb, c923cb80a5e2e3e57] : List (Rule (edge c93f309edc2b23d20))).get 32 13 18 (by decide) c29606831b3f0772f

theorem cc2d2daf74940c253 : Universal (edge c3a4e254d3a4bdfe0) 34 :=
  ScoreSeed.by_scores ([c9873b843ce81b6e9, ccb1fb7c82a911f71, ccb68dc043634cabc] : List (Rule (edge c3a4e254d3a4bdfe0))).get 34 14 18 (by decide) c1318627ea381b227

theorem ce57569bc7c6ccfff : Universal (edge c87aaa64551350fce) 36 :=
  PortOrder.by_crossing ([c03a9734cda304ee3, c99a0694825cdfcbf, c561ec854a6b04dae] : List (Rule (edge c87aaa64551350fce))).get ([ccab69e5d8968953d] : List (PortOrder.Rule (edge c87aaa64551350fce))).get 36 18 (by decide) (by decide) (by decide)

theorem c9237c5e282cff6e8 : Universal (edge c896d2bc18c345cc4) 38 :=
  by_window ([cf3a593185898f9ec, cb872178dabff77d3] : List (Rule (edge c896d2bc18c345cc4))).get 38 0 19 (by decide) (by decide)

theorem c7ef5aa6dc4073f57 : Universal (edge c4a54ad2acf0df7a7) 40 :=
  by_window ([c332a0a3046a4cb20, ced60aa660ff56993] : List (Rule (edge c4a54ad2acf0df7a7))).get 40 0 19 (by decide) (by decide)

theorem c39122ee6ecf70515 : Universal (edge ce599af90d21574f1) 42 :=
  by_window ([c7eab4a28f0ebe5c4, c8fdf4cdb06ad8b47] : List (Rule (edge ce599af90d21574f1))).get 42 0 19 (by decide) (by decide)

theorem s70pruned (j e : ℕ) (small : 12+j<22) (enough : s70coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c9cdd84ee7e7a0f6c) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ff68782138a0156 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cf6ccad3983591888) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2cd4f4f3d627bd94 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cdb17d778cc0c2b37) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c24c4f136c06cf3dc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c9022df6e5f38c10c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd09ff1aa5e051874 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c24d4d5728e3f3030) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c93f309edc2b23d20 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c13f1bb4517a0d631) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3a4e254d3a4bdfe0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cc2d2daf74940c253) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c87aaa64551350fce (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ce57569bc7c6ccfff) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c896d2bc18c345cc4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9237c5e282cff6e8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4a54ad2acf0df7a7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c7ef5aa6dc4073f57) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce599af90d21574f1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c39122ee6ecf70515) (by omega)

theorem s70tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s70coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9aaa046131571038)) (p:=8) (edge c9cdd84ee7e7a0f6c) {7} 3 ⟨s70labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c9cdd84ee7e7a0f6c) {7} (by exact @c7de5aa66c3703eb0)
    (by omega) (by decide) (fun h => by exact @s70pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cac0041126eda5519 : Universal (edge c677ed45dbf2eb869) 16 :=
  combine_pieces c677ed45dbf2eb869 cabba2ad7930d3572 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @cb24c1089d47ef8dc) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c67c4edf66fb063c7 : Rule (edge c9aaa046131571038) :=
  labelled_rule c9aaa046131571038 c677ed45dbf2eb869 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cac0041126eda5519) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c056e2e287c71e129 : Universal (edge c66e852736ad5f660) 17 :=
  combine_pieces c66e852736ad5f660 cb77a2d9fbea25e87 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 6 (by exact @c9bcc8e5651b2ac5c) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c809549650c96774e : Rule (edge c9aaa046131571038) :=
  labelled_rule c9aaa046131571038 c506505ea77394bb5 c66e852736ad5f660 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c056e2e287c71e129) (by decide) (by decide)

theorem c27a9a509215a51a0 : Universal (edge c9aaa046131571038) 29 :=
  ScoreSeed.by_scores ([c67c4edf66fb063c7, c809549650c96774e] : List (Rule (edge c9aaa046131571038))).get 29 13 16 (by decide) (PortOrder.turn_middle (D:=edge c9aaa046131571038) (E:=edge c0644aa1333426718) (by decide) cec19622c6f178a71 (by decide))

theorem s70r0t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 0 0) 29 :=
  SingleCatalog.placed _ c9aaa046131571038 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c27a9a509215a51a0) (by decide)

theorem cde4e0f52aea0dfb5 : Universal (edge cbf790b846c956fb8) 18 :=
  combine_pieces cbf790b846c956fb8 c185926d418f1c801 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c08669983f2732ed4) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c6e8df2589813abd5 : Rule (edge c6b36b5a97b931e5a) :=
  labelled_rule c6b36b5a97b931e5a c506505ea77394bb5 cbf790b846c956fb8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cde4e0f52aea0dfb5) (by decide) (by decide)

theorem c7960dafde0ac3f6e : Universal (edge c6b36b5a97b931e5a) 31 :=
  ScoreSeed.by_scores ([c6e8df2589813abd5, c6491580217e79257] : List (Rule (edge c6b36b5a97b931e5a))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge c6b36b5a97b931e5a) (E:=edge cc2bb0fd2c6af46ed) (by decide) ce6eff2c2c389ecb5 (by decide))

theorem s70r1t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c6b36b5a97b931e5a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c7960dafde0ac3f6e) (by decide)

theorem c3597db875545de61 : Universal (edge c50896657a08b8292) 18 :=
  by_window ([c0e4edb510d78945c, c68aed907a4e39cfb, cab0191cebb8ab178] : List (Rule (edge c50896657a08b8292))).get 18 0 8 (by decide) (by decide)

theorem c237d027ef9a49490 : Universal (edge c3cdb4e2230b81997) 19 :=
  combine_pieces c3cdb4e2230b81997 c50896657a08b8292 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c3597db875545de61) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c7bce846a1b6c0ec6 : Rule (edge cb134948ad7c4141a) :=
  labelled_rule cb134948ad7c4141a c506505ea77394bb5 c3cdb4e2230b81997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c237d027ef9a49490) (by decide) (by decide)

theorem cb21c5d5be0bb8ad9 : Universal (edge cb134948ad7c4141a) 33 :=
  ScoreSeed.by_scores ([c7bce846a1b6c0ec6, cd3e1092e2f50c71c] : List (Rule (edge cb134948ad7c4141a))).get 33 13 18 (by decide) (PortOrder.turn_middle (D:=edge cb134948ad7c4141a) (E:=edge ca91877a973064aa9) (by decide) c238da0e10281711a (by decide))

theorem s70r2t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cb134948ad7c4141a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb21c5d5be0bb8ad9) (by decide)

theorem c5da245fcad3a89d0 : Universal (edge c8ab36a4aa769cf46) 20 :=
  by_window ([c47cf07e9deb96b27, c2eaeaccaf29bca50, c1ed7a9ef87ac4ce8] : List (Rule (edge c8ab36a4aa769cf46))).get 20 0 8 (by decide) (by decide)

theorem ceb99957583ed2d97 : Universal (edge cde7308b441cb8bdc) 20 :=
  combine_pieces cde7308b441cb8bdc c8ab36a4aa769cf46 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c5da245fcad3a89d0) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c363ef6fcffae5431 : Rule (edge c67c2f43a46cf5d7e) :=
  labelled_rule c67c2f43a46cf5d7e c506505ea77394bb5 cde7308b441cb8bdc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ceb99957583ed2d97) (by decide) (by decide)

theorem c8a55abfac7713131 : Universal (edge c67c2f43a46cf5d7e) 35 :=
  ScoreSeed.by_scores ([c363ef6fcffae5431, cd67e79c116c3c10e, c4d6342846b851cac] : List (Rule (edge c67c2f43a46cf5d7e))).get 35 14 18 (by decide) (PortOrder.turn_middle (D:=edge c67c2f43a46cf5d7e) (E:=edge c73d850e1a5b47271) (by decide) ca2695e4a0f7cde16 (by decide))

theorem s70r3t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 3 0) 35 :=
  SingleCatalog.placed _ c67c2f43a46cf5d7e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c8a55abfac7713131) (by decide)

noncomputable def c998a591223cad296 : PortOrder.Rule (edge ce0722814ce2522a4) :=
  PortOrder.labelled ce0722814ce2522a4 (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @cbd632aee78718a7f) (by exact @c7227043c9b76d235))
    c198bfa4711a97cfc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce0722814ce2522a4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5) p)) (c198bfa4711a97cfc e.1) (c198bfa4711a97cfc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cb57bc6d05b32e046 : Universal (edge ce0722814ce2522a4) 37 :=
  PortOrder.by_crossing ([c17f35fc19f648719] : List (Rule (edge ce0722814ce2522a4))).get ([c8554277f8911df98, c998a591223cad296] : List (PortOrder.Rule (edge ce0722814ce2522a4))).get 37 18 (by decide) (by decide) (by decide)

theorem s70r4t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 4 0) 37 :=
  SingleCatalog.placed _ ce0722814ce2522a4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb57bc6d05b32e046) (by decide)

theorem s70r5t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 5 0) 39 :=
  SingleCatalog.placed _ cc1e67d29c695a11b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c7cdc7af492007e00) (by decide)

theorem s70r6t0 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 6 0) 41 :=
  SingleCatalog.placed _ cb10029f8c5014bad (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c885aba97b004df60) (by decide)

theorem c991a716ee724d808 : Universal (edge c3e6259244ff8af4f) 18 :=
  combine_pieces c3e6259244ff8af4f c527f608a0d684ac2 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c0a663b29edfd7403) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c95a0de9973c45412 : Rule (edge c2cd6991836267a7d) :=
  labelled_rule c2cd6991836267a7d c506505ea77394bb5 c3e6259244ff8af4f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c991a716ee724d808) (by decide) (by decide)

theorem c7c720d8a5c6bf881 : Universal (edge c1ea1786bf085689c) 18 :=
  combine_pieces c1ea1786bf085689c cb636cbaa71070ae1 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 4 (by exact @caa07fe77585a28f8) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def caa2ff61455289ff7 : Rule (edge c2cd6991836267a7d) :=
  labelled_rule c2cd6991836267a7d c1ea1786bf085689c c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c7c720d8a5c6bf881) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c71a9390ed665ff72 : Universal (edge c2cd6991836267a7d) 31 :=
  ScoreSeed.by_scores ([c95a0de9973c45412, caa2ff61455289ff7] : List (Rule (edge c2cd6991836267a7d))).get 31 13 17 (by decide) cdf082abae673b1e9

theorem s70r0t1 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 0 1) 31 :=
  SingleCatalog.placed _ c2cd6991836267a7d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c71a9390ed665ff72) (by decide)

theorem ceb4bc95fba7bbe58 : Universal (edge c8eb7011e6bb31e66) 17 :=
  by_window ([ce69dacf87e70d70f, c9e3431372c0caaaf] : List (Rule (edge c8eb7011e6bb31e66))).get 17 0 8 (by decide) (by decide)

theorem cdd65c36366b83e44 : Universal (edge c21caaf87e05e53c7) 19 :=
  combine_pieces c21caaf87e05e53c7 c8eb7011e6bb31e66 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @ceb4bc95fba7bbe58) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cc05a3899d94d7132 : Rule (edge c94b82ceaf57d1433) :=
  labelled_rule c94b82ceaf57d1433 c506505ea77394bb5 c21caaf87e05e53c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cdd65c36366b83e44) (by decide) (by decide)

theorem ca7fcc7aeb095174d : Universal (edge c94b82ceaf57d1433) 33 :=
  ScoreSeed.by_scores ([cc05a3899d94d7132, c1fbebf9a8e60b851] : List (Rule (edge c94b82ceaf57d1433))).get 33 13 18 (by decide) cb277ff8107c4d9e0

theorem s70r1t1 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 1 1) 33 :=
  SingleCatalog.placed _ c94b82ceaf57d1433 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca7fcc7aeb095174d) (by decide)

theorem c023a83c21c1726c4 : Universal (edge cbc1048bd6cd0b52b) 19 :=
  by_window ([cde75cf46af829834, c4b8cd3bc5208aee8, c3792659b25f501d1] : List (Rule (edge cbc1048bd6cd0b52b))).get 19 0 8 (by decide) (by decide)

theorem c6fcb88bc5ab86deb : Universal (edge cd0f17f0d343c62f2) 20 :=
  combine_pieces cd0f17f0d343c62f2 cbc1048bd6cd0b52b caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 6 (by exact @c023a83c21c1726c4) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c91441c0c643d917d : Rule (edge cf5511ce25870c9d8) :=
  labelled_rule cf5511ce25870c9d8 c506505ea77394bb5 cd0f17f0d343c62f2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c6fcb88bc5ab86deb) (by decide) (by decide)

theorem c6b6202963d89f0c8 : Universal (edge cf5511ce25870c9d8) 35 :=
  ScoreSeed.by_scores ([c91441c0c643d917d, cfcb67bd87bc38c5f, cd679f0c1b7376b80] : List (Rule (edge cf5511ce25870c9d8))).get 35 14 18 (by decide) c3819163cc096f10d

theorem s70r2t1 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 2 1) 35 :=
  SingleCatalog.placed _ cf5511ce25870c9d8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c6b6202963d89f0c8) (by decide)

noncomputable def c89c836cf1f564669 : PortOrder.Rule (edge ccaa7f23356816cb5) :=
  PortOrder.labelled ccaa7f23356816cb5 (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @c0f64ac4b6b143387) (by exact @c7227043c9b76d235))
    c198bfa4711a97cfc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccaa7f23356816cb5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5) p)) (c198bfa4711a97cfc e.1) (c198bfa4711a97cfc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4bececf063b7ef83 : Universal (edge ccaa7f23356816cb5) 37 :=
  PortOrder.by_crossing ([c1cec277176c8061f] : List (Rule (edge ccaa7f23356816cb5))).get ([cec4aea3591e16731, c89c836cf1f564669] : List (PortOrder.Rule (edge ccaa7f23356816cb5))).get 37 18 (by decide) (by decide) (by decide)

theorem s70r3t1 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 3 1) 37 :=
  SingleCatalog.placed _ ccaa7f23356816cb5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c4bececf063b7ef83) (by decide)

theorem s70r4t1 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 4 1) 39 :=
  SingleCatalog.placed _ cdcec30c02fc4b14b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c2d9f28a13d23a939) (by decide)

theorem c394e1b1fa9b0c2c1 : Universal (edge c597ec5fbec035c83) 18 :=
  by_window ([cc43c25793d9a4fd9, c373fac7d24736205] : List (Rule (edge c597ec5fbec035c83))).get 18 0 9 (by decide) (by decide)

theorem cef438ee00c36c97d : Universal (edge cb0fb8b1f298a61ba) 19 :=
  combine_pieces cb0fb8b1f298a61ba c597ec5fbec035c83 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c394e1b1fa9b0c2c1) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cbfb61fc165596ac1 : Rule (edge cdaf3337da0a03e03) :=
  labelled_rule cdaf3337da0a03e03 c506505ea77394bb5 cb0fb8b1f298a61ba ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cef438ee00c36c97d) (by decide) (by decide)

theorem c08d4741500eea7e6 : Universal (edge cdaf3337da0a03e03) 33 :=
  ScoreSeed.by_scores ([cbfb61fc165596ac1, cb01b868c722ddd29] : List (Rule (edge cdaf3337da0a03e03))).get 33 13 18 (by decide) cec07dc33fb503e7c

theorem s70r0t2 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 0 2) 33 :=
  SingleCatalog.placed _ cdaf3337da0a03e03 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c08d4741500eea7e6) (by decide)

theorem c3cb5c3f00c5e7faa : Universal (edge c9178c841c530038c) 20 :=
  by_window ([cedef907614889930, c763c8d33b026b3ee] : List (Rule (edge c9178c841c530038c))).get 20 0 9 (by decide) (by decide)

theorem c0222583168db0391 : Universal (edge c21cb3fdb07318bf4) 20 :=
  combine_pieces c21cb3fdb07318bf4 c9178c841c530038c caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c3cb5c3f00c5e7faa) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c26cc8d8044201852 : Rule (edge c4a89b92b932d2fc3) :=
  labelled_rule c4a89b92b932d2fc3 c506505ea77394bb5 c21cb3fdb07318bf4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c0222583168db0391) (by decide) (by decide)

theorem c068c4adfa717e223 : Universal (edge c4a89b92b932d2fc3) 35 :=
  ScoreSeed.by_scores ([c26cc8d8044201852, cb74bc36c63270cf4, c6730fc514b7c7fbe] : List (Rule (edge c4a89b92b932d2fc3))).get 35 14 18 (by decide) c4d69abf2199006f8

theorem s70r1t2 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 1 2) 35 :=
  SingleCatalog.placed _ c4a89b92b932d2fc3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c068c4adfa717e223) (by decide)

noncomputable def cf325ae86e82c5825 : PortOrder.Rule (edge c30026c29f5f73d90) :=
  PortOrder.labelled c30026c29f5f73d90 (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5) (PortOrder.four_bounds ce7958b67b4d8b11b c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5 (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235) (by exact @cfe15274fec0336ac) (by exact @c7227043c9b76d235))
    c198bfa4711a97cfc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30026c29f5f73d90.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests ce7958b67b4d8b11b c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5) p)) (c198bfa4711a97cfc e.1) (c198bfa4711a97cfc e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cfa6d4a26981a5614 : Universal (edge c30026c29f5f73d90) 37 :=
  PortOrder.by_crossing ([c544648179b351cde] : List (Rule (edge c30026c29f5f73d90))).get ([cd87e34591004f7ba, cf325ae86e82c5825] : List (PortOrder.Rule (edge c30026c29f5f73d90))).get 37 18 (by decide) (by decide) (by decide)

theorem s70r2t2 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 2 2) 37 :=
  SingleCatalog.placed _ c30026c29f5f73d90 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cfa6d4a26981a5614) (by decide)

theorem c6ac5fbc1c9dba76a : Universal (edge c4398c0d5ae821fc6) 20 :=
  by_window ([ca3d3c2204105264c, c3a7f29259eb85a2e] : List (Rule (edge c4398c0d5ae821fc6))).get 20 0 10 (by decide) (by decide)

theorem cc50659bb14f66d07 : Universal (edge c68885c96cb579d58) 20 :=
  combine_pieces c68885c96cb579d58 c4398c0d5ae821fc6 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c6ac5fbc1c9dba76a) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c8e36fa8d539c197b : Rule (edge c202e76f850684c3c) :=
  labelled_rule c202e76f850684c3c c506505ea77394bb5 c68885c96cb579d58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cc50659bb14f66d07) (by decide) (by decide)

theorem c0b4ea3776ded50aa : Universal (edge c202e76f850684c3c) 35 :=
  ScoreSeed.by_scores ([c8e36fa8d539c197b, c5334b5359aa76901, c8e05a776ddff93ad] : List (Rule (edge c202e76f850684c3c))).get 35 14 18 (by decide) c6185aed337b5fa93

theorem s70r0t3 : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true 0 3) 35 :=
  SingleCatalog.placed _ c202e76f850684c3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c0b4ea3776ded50aa) (by decide)

theorem s70proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9aaa046131571038) 8 true r t)
    (29+2*r+2*t+s70cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9aaa046131571038) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s70cost r t)
  unfold s70cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s70r0t3 R ht
  exact s70tail r t _ (by omega) (by omega) R ht

noncomputable def s70 : SingleCatalog.Site :=
  ⟨"c16-206672818",c9aaa046131571038,8,true,s70cost,0,s70cap,fun r t => by exact @s70proved r t⟩

theorem c90475726e87d3b90 : Universal (edge cec4649e2d1427457) 28 :=
  by_window ([ce8f775e55bff10c6, cab0157277f5ee4f3] : List (Rule (edge cec4649e2d1427457))).get 28 0 14 (by decide) (by decide)

theorem c06a257ae76e0bfb6 : Universal (edge c3bbb6cc86dedfcbd) 30 :=
  PortOrder.by_crossing ([c5ed6845fcda9ee98, c8946fe05037607f5] : List (Rule (edge c3bbb6cc86dedfcbd))).get ([c33a1b8d7fbc15a28] : List (PortOrder.Rule (edge c3bbb6cc86dedfcbd))).get 30 15 (by decide) (by decide) (by decide)

theorem c4cfe614f926f3eb3 : Universal (edge cfee6871fd5e1bd35) 32 :=
  by_window ([c685b2b67b259d68e, c00654c0201cdd507] : List (Rule (edge cfee6871fd5e1bd35))).get 32 0 16 (by decide) (by decide)

theorem s71pruned (j e : ℕ) (small : 12+j<17) (enough : s71coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cbd2d4712b9cbdd86) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6330b321cca013aa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ca14c473c120c0899) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc42ca786b99fb5d3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c6c8c0ab918f9598e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cec4649e2d1427457 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c90475726e87d3b90) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3bbb6cc86dedfcbd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c06a257ae76e0bfb6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfee6871fd5e1bd35 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c4cfe614f926f3eb3) (by omega)

theorem s71tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s71coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce2e9ddfbe6033a42) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ce2e9ddfbe6033a42)) (p:=8) (edge cbd2d4712b9cbdd86) {7} 3 ⟨s71labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge cbd2d4712b9cbdd86) {7} (by exact @ce5e8d33b1f2cf221)
    (by omega) (by decide) (fun h => by exact @s71pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cdff3940346e6f5f0 : Universal (edge cc101a44942199836) 16 :=
  combine_pieces cc101a44942199836 cabba2ad7930d3572 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @cb24c1089d47ef8dc) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c79fa14aa98a6f7f4 : Rule (edge ce2e9ddfbe6033a42) :=
  labelled_rule ce2e9ddfbe6033a42 c506505ea77394bb5 cc101a44942199836 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cdff3940346e6f5f0) (by decide) (by decide)

theorem c4e41afb2124a594a : Universal (edge ce2e9ddfbe6033a42) 29 :=
  ScoreSeed.by_scores ([c79fa14aa98a6f7f4, c9742c2e5903918dc] : List (Rule (edge ce2e9ddfbe6033a42))).get 29 12 15 (by decide) (PortOrder.turn_middle (D:=edge ce2e9ddfbe6033a42) (E:=edge c6073e522c0f9334e) (by decide) c96a0b5cc65bfaf13 (by decide))

theorem s71r0t0 : Universal (PendantPivot.Growth (edge ce2e9ddfbe6033a42) 8 true 0 0) 29 :=
  SingleCatalog.placed _ ce2e9ddfbe6033a42 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4e41afb2124a594a) (by decide)

theorem c16f1f7be9817fdea : Universal (edge ca1673b9e5412d972) 19 :=
  combine_pieces ca1673b9e5412d972 c4403842d15b5e65f ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 4 (by exact @cc64836a687059fd2) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c62af7a5d85dd92b0 : Rule (edge cc9c8a99a248832d7) :=
  labelled_rule cc9c8a99a248832d7 c506505ea77394bb5 ca1673b9e5412d972 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c16f1f7be9817fdea) (by decide) (by decide)

def c909568b354a865cc : Rule (edge cc9c8a99a248832d7) :=
  labelled_rule cc9c8a99a248832d7 ca7041f2c8a3cbc40 c185926d418f1c801 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    6 16 (by exact @c7ef576e8d13563da) (by exact @c08669983f2732ed4) (by decide) (by decide)

theorem cf3607e692c6da7cc : Universal (edge cc9c8a99a248832d7) 31 :=
  PortOrder.by_crossing ([c62af7a5d85dd92b0, c909568b354a865cc] : List (Rule (edge cc9c8a99a248832d7))).get ([c0fec15e1823881f8] : List (PortOrder.Rule (edge cc9c8a99a248832d7))).get 31 15 (by decide) (by decide) (by decide)

theorem s71r1t0 : Universal (PendantPivot.Growth (edge ce2e9ddfbe6033a42) 8 true 1 0) 31 :=
  SingleCatalog.placed _ cc9c8a99a248832d7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cf3607e692c6da7cc) (by decide)

theorem s71proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce2e9ddfbe6033a42) 8 true r t)
    (29+2*r+2*t+s71cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce2e9ddfbe6033a42) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s71cost r t)
  unfold s71cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s71r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s71r1t0 R ht
  exact s71tail r t _ (by omega) (by omega) R ht

noncomputable def s71 : SingleCatalog.Site :=
  ⟨"c16-206673138",ce2e9ddfbe6033a42,8,true,s71cost,0,s71cap,fun r t => by exact @s71proved r t⟩

theorem c10dec325eac29767 : Universal (edge c288ebe2646a1b737) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c288ebe2646a1b737))).get ([c5a17d944ae2c26aa] : List (PortOrder.Rule (edge c288ebe2646a1b737))).get 34 17 (by decide) (by decide) (by decide)

theorem c5f70c6fd9a958d7a : Universal (edge c1c5ce25d967f5aef) 36 :=
  ScoreSeed.by_scores ([c431e005359e01000, cffb62426463f88dc, cd36e813ca698e30f] : List (Rule (edge c1c5ce25d967f5aef))).get 36 16 19 (by decide) c25516392c93f5b1e

theorem c0b7e44799af2fce0 : Universal (edge cada29c9f4a10e73f) 38 :=
  ScoreSeed.by_scores ([c77aa85f4851ff758, c72b87e1c0675246b, c9651d8c41a634860] : List (Rule (edge cada29c9f4a10e73f))).get 38 17 19 (by decide) c7d986e4133b4bf20

theorem s95pruned (j e : ℕ) (small : 12+j<22) (enough : s95coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cccd066a6520e3343) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9b15bf978d48d3c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ca6d882e1cb0d2eb5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccfe13069b077e2d4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ce118dabdf875ee62) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c62888cf5d3a65f60 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd8655387a1fdd24c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c20ec069b7e68aaab (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cee912aa461a62e5e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cce6a3af7d6b093b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cbf3c95f213c42cc2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c288ebe2646a1b737 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c10dec325eac29767) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1c5ce25d967f5aef (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c5f70c6fd9a958d7a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cada29c9f4a10e73f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0b7e44799af2fce0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c30bd36c46dc25bc0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cb071df4f49adcf6b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdd92a483803d22d7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ceb5f4432b368f957) (by omega)

theorem s95tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s95coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cad1b2706365cedde)) (p:=12) (edge cccd066a6520e3343) {11} 3 ⟨s95labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cccd066a6520e3343) {11} (by exact @ca20811b7eaf2f95b)
    (by omega) (by decide) (fun h => by exact @s95pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s95r1t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c4a85bb0bb15543f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ccbd174dabdf6ab0e) (by decide)

theorem s95r2t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cae7dd1ba0a3e4477 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb34c5e999bfc1f1b) (by decide)

theorem s95r3t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c794e1505994363f7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c50ba8a6f95296419) (by decide)

theorem s95r4t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cd62d6a5597271707 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd649c07663b568ba) (by decide)

theorem ce1b69d53af8b61b9 : Universal (edge c74300c364189ec18) 39 :=
  ScoreSeed.by_scores ([c351bf24a1d94a862, c566516ce27af60fa, c20e35b07c120f4b9, cb4140f0477784f60] : List (Rule (edge c74300c364189ec18))).get 39 17 19 (by decide) c0e9e4a77c31dd545

theorem s95r5t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c74300c364189ec18 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce1b69d53af8b61b9) (by decide)

theorem cb4c4cba9fc3537e4 : Universal (edge c303456a9df6e27a5) 28 :=
  combine_pieces c303456a9df6e27a5 c69fb38d1ea3da110 c767e3e2cfe3bc60c ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 16 (by exact @c3c352c3bc19db501) (by exact @c28f1205d3b3c9e32) (by decide) (by decide)

def cd2a95aa39a1cbda3 : Rule (edge c1c0b4d47d2abdc21) :=
  labelled_rule c1c0b4d47d2abdc21 c506505ea77394bb5 c303456a9df6e27a5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cb4c4cba9fc3537e4) (by decide) (by decide)

theorem c28d2e96c6a848571 : Universal (edge c1c0b4d47d2abdc21) 41 :=
  by_window ([cd2a95aa39a1cbda3, c905b7e04c5dd68f5, ca10350b7978d13be] : List (Rule (edge c1c0b4d47d2abdc21))).get 41 0 20 (by decide) (by decide)

theorem s95r6t0 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c1c0b4d47d2abdc21 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c28d2e96c6a848571) (by decide)

theorem s95r0t1 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cda15b665f36b297d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c3cadcee5a292b264) (by decide)

theorem s95r1t1 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c6eeafd37b56d834b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5c82a41c844cfb82) (by decide)

theorem s95r2t1 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cd78ea0cd13937b30 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c64e1cf796a427a87) (by decide)

theorem s95r3t1 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 3 1) 37 :=
  SingleCatalog.placed _ ca51802697f9a225a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ceeb67450de94f3d1) (by decide)

def cc603541a45ce000f : Rule (edge c704b553183dc0903) :=
  labelled_rule c704b553183dc0903 ca9363562ad1e8d89 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c206ec60752a6db4d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbd65ab2eebe84341 : Rule (edge c704b553183dc0903) :=
  labelled_rule c704b553183dc0903 c506505ea77394bb5 cde56b746b57b3cd5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @ceba29f369a379aa3) (by decide) (by decide)

theorem cf3d1e984e5098c81 : Universal (edge c704b553183dc0903) 39 :=
  ScoreSeed.by_scores ([cc603541a45ce000f, cbd65ab2eebe84341, cb58eaaf9fe7f1774, c4ca4f94fb421a37d] : List (Rule (edge c704b553183dc0903))).get 39 17 19 (by decide) c50aa63323a187016

theorem s95r4t1 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c704b553183dc0903 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cf3d1e984e5098c81) (by decide)

theorem s95r0t2 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c9d5d73e73754e76e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c1e5c4cdafeb1d4da) (by decide)

theorem s95r1t2 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c1bb45a4bc0cbb6d6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cc2c565e6e3db508d) (by decide)

theorem s95r2t2 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c4f557e47b81c57ce (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cc7426a053d6b21b8) (by decide)

theorem s95r0t3 : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c032c3980f29d3936 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c66ed80bdf92cb1a7) (by decide)

theorem s95proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cad1b2706365cedde) 12 true r t)
    (29+2*r+2*t+s95cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cad1b2706365cedde) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s95cost r t)
  unfold s95cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s95r0t3 R ht
  exact s95tail r t _ (by omega) (by omega) R ht

noncomputable def s95 : SingleCatalog.Site :=
  ⟨"c16-313771263",cad1b2706365cedde,12,true,s95cost,0,s95cap,fun r t => by exact @s95proved r t⟩

theorem c4cd90abaaaae41c0 : Universal (edge cd4640ae04deffe64) 22 :=
  by_window ([c9d16037277a97f67] : List (Rule (edge cd4640ae04deffe64))).get 22 0 11 (by decide) (by decide)

theorem s118tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s118coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6a1b9a36ef085ae1)) (p:=12) (edge cd4640ae04deffe64) {0} 3 ⟨s118labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cd4640ae04deffe64) {0} (by exact @c4cd90abaaaae41c0)
    (by omega) (by decide) (fun h => by exact @s118pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s118r5t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c71f2298d0fbe79b2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ca4b95cd5ea1a7328) (by decide)

noncomputable def c8ce055a0bb866ace : PortOrder.Rule (edge c8da2e599f51dd7ce) :=
  PortOrder.labelled c8da2e599f51dd7ce (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c473e153c8f64cfbb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c473e153c8f64cfbb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf782d5ad6ed69710) (by exact @c7227043c9b76d235))
    c493e2c340f116be8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c8da2e599f51dd7ce.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c473e153c8f64cfbb c506505ea77394bb5) p)) (c493e2c340f116be8 e.1) (c493e2c340f116be8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c29e2d5bf01b53c92 : Universal (edge c8da2e599f51dd7ce) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8da2e599f51dd7ce))).get ([c8ce055a0bb866ace, c8ee97df45ea2eb51] : List (PortOrder.Rule (edge c8da2e599f51dd7ce))).get 41 20 (by decide) (by decide) (by decide)

theorem s118r6t0 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c8da2e599f51dd7ce (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c29e2d5bf01b53c92) (by decide)

theorem cfaef2636669576ff : Universal (edge cb34c21d190dfeaa5) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb34c21d190dfeaa5))).get ([c60c09ada838ee6c5, cbb87cc9c8df003f5] : List (PortOrder.Rule (edge cb34c21d190dfeaa5))).get 39 19 (by decide) (by decide) (by decide)

theorem s118r4t1 : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true 4 1) 39 :=
  SingleCatalog.placed _ cb34c21d190dfeaa5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cfaef2636669576ff) (by decide)

theorem s118proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true r t)
    (29+2*r+2*t+s118cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6a1b9a36ef085ae1) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s118cost r t)
  unfold s118cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s118r0t3 R ht
  exact s118tail r t _ (by omega) (by omega) R ht

noncomputable def s118 : SingleCatalog.Site :=
  ⟨"c16-328613586",c6a1b9a36ef085ae1,12,true,s118cost,0,s118cap,fun r t => by exact @s118proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

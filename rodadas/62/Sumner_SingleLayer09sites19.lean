import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x07
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s19proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cdded49ff8987272c) 6 true r t)
    (29+2*r+2*t+s19cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cdded49ff8987272c) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s19cost r t)
  unfold s19cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s19r1t2 R ht
  exact s19tail r t _ (by omega) (by omega) R ht

noncomputable def s19 : SingleCatalog.Site :=
  ⟨"c16-028564429",cdded49ff8987272c,6,true,s19cost,0,s19cap,fun r t => by exact @s19proved r t⟩

theorem s67pruned (j e : ℕ) (small : 12+j<22) (enough : s67coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2737c131aef2ca3e) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c320208c0cf08b23e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cd11e4c592f771d45) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd6a555abd321da91 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c7c160b45e3c4659a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbf708d3be68e10f9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c70c604309a5d4515) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc176c337dcb6293d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c712c54c27b4f7b9e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c463026ed5cb0cb0d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5231c51108c5db20) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca3b6859947047d70 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c00ec6bd09ad1b2fa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb0155da1bc6b8b53 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c1c2a9038f5fe668c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cafdbc4a3f3bebe1f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c227fbf3dfd5d72a0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbb980ef19fedfc77 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6542e42fb7fb5a94) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca268bdedab661bf2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cc99074605f8ff659) (by omega)

theorem s67tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s67coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cf15e88f92b5519f3)) (p:=8) (edge c2737c131aef2ca3e) {7} 3 ⟨s67labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c2737c131aef2ca3e) {7} (by exact @c9f6ed4013f9e3745)
    (by omega) (by decide) (fun h => by exact @s67pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c4d3d2dea86eb2e8b : Universal (edge cf15e88f92b5519f3) 29 :=
  ScoreSeed.by_scores ([c95e315ac3ca1d4bc, c80399cbca5e3d5a4] : List (Rule (edge cf15e88f92b5519f3))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge cf15e88f92b5519f3) (E:=edge cc5f849d611dfc464) (by decide) c1914afae2c48f806 (by decide))

theorem s67r0t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 0 0) 29 :=
  SingleCatalog.placed _ cf15e88f92b5519f3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4d3d2dea86eb2e8b) (by decide)

theorem cfdd2928937d14e4c : Universal (edge c3fc2de7f73d984b0) 18 :=
  combine_pieces c3fc2de7f73d984b0 c4af5bd268309c073 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    18 4 (by exact @c82a80f8012dde9d4) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def ca5e1efc517d57935 : Rule (edge c14fd2d1e930e139b) :=
  labelled_rule c14fd2d1e930e139b c506505ea77394bb5 c3fc2de7f73d984b0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cfdd2928937d14e4c) (by decide) (by decide)

theorem c2b99dd3a6c9cb00f : Universal (edge c14fd2d1e930e139b) 31 :=
  ScoreSeed.by_scores ([ca5e1efc517d57935, cc98b64e72a482bac] : List (Rule (edge c14fd2d1e930e139b))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge c14fd2d1e930e139b) (E:=edge c51c0d39488460839) (by decide) c5c21815c57c45466 (by decide))

theorem s67r1t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c14fd2d1e930e139b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c2b99dd3a6c9cb00f) (by decide)

theorem c44c9d928cb55b034 : Universal (edge cafb9d93bde94a913) 21 :=
  combine_pieces cafb9d93bde94a913 cd47554fa18260fdc c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    21 4 (by exact @c9d2cdf8b194cbe4d) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c78d8e131bf3782c5 : Rule (edge cccfb047d632c51ee) :=
  labelled_rule cccfb047d632c51ee c506505ea77394bb5 cafb9d93bde94a913 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c44c9d928cb55b034) (by decide) (by decide)

theorem cb1249887d0d50318 : Universal (edge cccfb047d632c51ee) 33 :=
  ScoreSeed.by_scores ([c736e3f817ee41b7e, c78d8e131bf3782c5, c2f90ff81ae129edb] : List (Rule (edge cccfb047d632c51ee))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge cccfb047d632c51ee) (E:=edge c1443373dac6a67ae) (by decide) c093f6e0cec648439 (by decide))

theorem s67r2t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cccfb047d632c51ee (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb1249887d0d50318) (by decide)

theorem cc7d3c2ca7d4d5237 : Universal (edge c61a7faff0ea4053a) 22 :=
  combine_pieces c61a7faff0ea4053a cd3947a38af4d321a c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @c5f786fa4aa5c8e81) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cf886e1357c8505d3 : Rule (edge cd3c6c5558284406d) :=
  labelled_rule cd3c6c5558284406d c506505ea77394bb5 c61a7faff0ea4053a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cc7d3c2ca7d4d5237) (by decide) (by decide)

theorem c2b4c3e7d8605a7ca : Universal (edge cd3c6c5558284406d) 35 :=
  ScoreSeed.by_scores ([c195d07446dd3a1b6, cf886e1357c8505d3, cb9d9e87231a66b02] : List (Rule (edge cd3c6c5558284406d))).get 35 14 19 (by decide) (PortOrder.turn_middle (D:=edge cd3c6c5558284406d) (E:=edge cef441623f5ea7a6d) (by decide) c2802e614f434cd79 (by decide))

theorem s67r3t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 3 0) 35 :=
  SingleCatalog.placed _ cd3c6c5558284406d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2b4c3e7d8605a7ca) (by decide)

theorem c3210a6cff44d1377 : Universal (edge cbe4fd106129ae851) 24 :=
  combine_pieces cbe4fd106129ae851 c21b6e05bc4734963 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @c374adaf32c7290dd) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cf43266e80612ea45 : Rule (edge c49a51d1dc52b9e09) :=
  labelled_rule c49a51d1dc52b9e09 c506505ea77394bb5 cbe4fd106129ae851 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3210a6cff44d1377) (by decide) (by decide)

theorem c2e9b05cf92d8b07f : Universal (edge c49a51d1dc52b9e09) 37 :=
  ScoreSeed.by_scores ([c834502224daf33a9, cf43266e80612ea45, c209359a86ebdab5d, c2e5c68ff295a2c7c] : List (Rule (edge c49a51d1dc52b9e09))).get 37 15 19 (by decide) (PortOrder.turn_middle (D:=edge c49a51d1dc52b9e09) (E:=edge c6c53025eee26ba11) (by decide) c2b1fc43e3a768ffa (by decide))

theorem s67r4t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 4 0) 37 :=
  SingleCatalog.placed _ c49a51d1dc52b9e09 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2e9b05cf92d8b07f) (by decide)

theorem cc11775dc5c42d4ff : Universal (edge c9382cab5fb4d5704) 26 :=
  by_window ([c4e9524572abb45fe, c73c679fc8828ba28, cdf15297d7d485289] : List (Rule (edge c9382cab5fb4d5704))).get 26 0 11 (by decide) (by decide)

theorem cbe1eb159c6874d23 : Universal (edge c4573511f7720295e) 26 :=
  combine_pieces c4573511f7720295e c9382cab5fb4d5704 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @cc11775dc5c42d4ff) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c9b72ff3940b32439 : Rule (edge c332876c96446f223) :=
  labelled_rule c332876c96446f223 c506505ea77394bb5 c4573511f7720295e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cbe1eb159c6874d23) (by decide) (by decide)

theorem c5fceadee1c2ff3f6 : Universal (edge c332876c96446f223) 39 :=
  ScoreSeed.by_scores ([cb140b2ecdea3235f, c9b72ff3940b32439, ccc1e513320f9c7e3, c0e02be488fb39dfb] : List (Rule (edge c332876c96446f223))).get 39 16 19 (by decide) c8487dce79302734d

theorem s67r5t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 5 0) 39 :=
  SingleCatalog.placed _ c332876c96446f223 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5fceadee1c2ff3f6) (by decide)

theorem c3795abcd1c32fed0 : Universal (edge c2221a74d52d32541) 41 :=
  PortOrder.by_crossing ([c9c73e8a0324c0f9b] : List (Rule (edge c2221a74d52d32541))).get ([c09a524341fbbddf8] : List (PortOrder.Rule (edge c2221a74d52d32541))).get 41 20 (by decide) (by decide) (by decide)

theorem s67r6t0 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 6 0) 41 :=
  SingleCatalog.placed _ c2221a74d52d32541 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c3795abcd1c32fed0) (by decide)

theorem c5beb0d7a59c7f108 : Universal (edge cf555af28635c0184) 18 :=
  combine_pieces cf555af28635c0184 c850b2369eddfa775 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    18 4 (by exact @c4e36d5bb57bdbac7) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def ce8d7ecc14526fa9f : Rule (edge cf48ae5e57ebac83f) :=
  labelled_rule cf48ae5e57ebac83f c506505ea77394bb5 cf555af28635c0184 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5beb0d7a59c7f108) (by decide) (by decide)

theorem cc4a5dd5f844ef75d : Universal (edge cf48ae5e57ebac83f) 31 :=
  ScoreSeed.by_scores ([ce8d7ecc14526fa9f, c9b526e1bc37c59c2] : List (Rule (edge cf48ae5e57ebac83f))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge cf48ae5e57ebac83f) (E:=edge c597781f6656d26d7) (by decide) c597dad4f45cf7268 (by decide))

theorem s67r0t1 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 0 1) 31 :=
  SingleCatalog.placed _ cf48ae5e57ebac83f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc4a5dd5f844ef75d) (by decide)

def cd75fbbe42e730786 : Rule (edge ca7c163a4ac13beea) :=
  labelled_rule ca7c163a4ac13beea c506505ea77394bb5 cba15b302c770cfea ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c5a51dad470304987) (by decide) (by decide)

theorem c04dec93416b6340b : Universal (edge ca7c163a4ac13beea) 20 :=
  by_window ([cd75fbbe42e730786, c0edc0d17449a1f56, c7df77c1babdfcd2f] : List (Rule (edge ca7c163a4ac13beea))).get 20 0 9 (by decide) (by decide)

theorem caf7aca268e1715de : Universal (edge c0e8ec3f9ff1bacd5) 20 :=
  combine_pieces c0e8ec3f9ff1bacd5 ca7c163a4ac13beea c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @c04dec93416b6340b) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c92c939c7eafec27c : Rule (edge c01d7b5f53cf42ea3) :=
  labelled_rule c01d7b5f53cf42ea3 c506505ea77394bb5 c0e8ec3f9ff1bacd5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @caf7aca268e1715de) (by decide) (by decide)

theorem cc6fa811daa69aa00 : Universal (edge c01d7b5f53cf42ea3) 33 :=
  ScoreSeed.by_scores ([c92c939c7eafec27c, c1595a0a9b5f7422d] : List (Rule (edge c01d7b5f53cf42ea3))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge c01d7b5f53cf42ea3) (E:=edge c446bb0c99fe8641b) (by decide) c8e5ed1a80fb522eb (by decide))

theorem s67r1t1 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 1 1) 33 :=
  SingleCatalog.placed _ c01d7b5f53cf42ea3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc6fa811daa69aa00) (by decide)

def c0eb6a85a220e4054 : Rule (edge c861afeffebf83278) :=
  labelled_rule c861afeffebf83278 c506505ea77394bb5 cba43a8636f72a1f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ca0d50e8a5bb853df) (by decide) (by decide)

theorem c77da068f83d1b6c3 : Universal (edge c861afeffebf83278) 22 :=
  by_window ([c0eb6a85a220e4054, cdc2323c5b30729c3] : List (Rule (edge c861afeffebf83278))).get 22 0 11 (by decide) (by decide)

theorem cbe9597a64d801acc : Universal (edge cc3018cae8157bcdd) 22 :=
  combine_pieces cc3018cae8157bcdd c861afeffebf83278 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @c77da068f83d1b6c3) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c43661fdea01f0fbd : Rule (edge c16e70198f1d4e3df) :=
  labelled_rule c16e70198f1d4e3df c506505ea77394bb5 cc3018cae8157bcdd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbe9597a64d801acc) (by decide) (by decide)

theorem c50480ba88c214b98 : Universal (edge c16e70198f1d4e3df) 35 :=
  ScoreSeed.by_scores ([cb19c78224a55983b, c43661fdea01f0fbd, c015d8066201f3009] : List (Rule (edge c16e70198f1d4e3df))).get 35 14 19 (by decide) (PortOrder.turn_middle (D:=edge c16e70198f1d4e3df) (E:=edge c6987284cb714fe42) (by decide) ca4d68b96f43db61f (by decide))

theorem s67r2t1 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c16e70198f1d4e3df (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c50480ba88c214b98) (by decide)

theorem cb57e750c3f806d19 : Universal (edge c4d61ab24142eb185) 23 :=
  combine_pieces c4d61ab24142eb185 c532b3ac500d8b11c c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @c7561617e9b2f93d3) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c9ecd332009f5ca0b : Rule (edge cf5e872a498fe2c5d) :=
  labelled_rule cf5e872a498fe2c5d c506505ea77394bb5 c4d61ab24142eb185 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cb57e750c3f806d19) (by decide) (by decide)

theorem cd366f68e2dce792c : Universal (edge cf5e872a498fe2c5d) 37 :=
  ScoreSeed.by_scores ([cd60c33e09e6fd447, c9ecd332009f5ca0b, c32d304a01009cedd] : List (Rule (edge cf5e872a498fe2c5d))).get 37 15 19 (by decide) c4af86f18e2f6c634

theorem s67r3t1 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 3 1) 37 :=
  SingleCatalog.placed _ cf5e872a498fe2c5d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cd366f68e2dce792c) (by decide)

def ca5cb00eb103a21de : Rule (edge c59bb507f1df969ef) :=
  labelled_rule c59bb507f1df969ef c506505ea77394bb5 cd690ae90d36c11e8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c99276c6301f6e218) (by decide) (by decide)

theorem c2398e7ff725996fb : Universal (edge c59bb507f1df969ef) 25 :=
  by_window ([c934ba6c1bd15849c, ca5cb00eb103a21de, cb4ccd3eb8648dd8e] : List (Rule (edge c59bb507f1df969ef))).get 25 0 11 (by decide) (by decide)

theorem ca65cf0c748e8f380 : Universal (edge c16522d8d3ea550a5) 25 :=
  combine_pieces c16522d8d3ea550a5 c59bb507f1df969ef c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c2398e7ff725996fb) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cd5437b806cc1bc18 : Rule (edge c4ce75da3f0864a8c) :=
  labelled_rule c4ce75da3f0864a8c c506505ea77394bb5 c16522d8d3ea550a5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @ca65cf0c748e8f380) (by decide) (by decide)

theorem c17c15870f37b3a85 : Universal (edge c4ce75da3f0864a8c) 39 :=
  ScoreSeed.by_scores ([cf4e688c9003081ae, cd5437b806cc1bc18, c6d99ea06716d4f56, c53e474ea7113cc91] : List (Rule (edge c4ce75da3f0864a8c))).get 39 16 19 (by decide) c103ed71f473ad55c

theorem s67r4t1 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 4 1) 39 :=
  SingleCatalog.placed _ c4ce75da3f0864a8c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c17c15870f37b3a85) (by decide)

theorem s67r0t2 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 0 2) 34 :=
  SingleCatalog.placed _ c9bb11053581b48a4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c92dc0c6733024caf) (by decide)

theorem cf0b5e4c7a58133c0 : Universal (edge c0eab5f88fc932349) 21 :=
  ScoreSeed.by_scores ([cd4411172ff9419e2, c3c2df47265b11c51, c25d0740014d4d32e] : List (Rule (edge c0eab5f88fc932349))).get 21 5 10 (by decide) cbdd84380ca1530e4

theorem c5951cc2130ba5abb : Universal (edge cd94545877b80ce85) 21 :=
  combine_pieces cd94545877b80ce85 c0eab5f88fc932349 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @cf0b5e4c7a58133c0) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c5d2b9bec1b2fcfcd : Rule (edge c5dc342aac36b3a9b) :=
  labelled_rule c5dc342aac36b3a9b c506505ea77394bb5 cd94545877b80ce85 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c5951cc2130ba5abb) (by decide) (by decide)

theorem c3f296e2c7efe5a27 : Universal (edge c5dc342aac36b3a9b) 35 :=
  ScoreSeed.by_scores ([c5d2b9bec1b2fcfcd, c4560b2df8e99c758, ca47d8d4d37ec7ebf] : List (Rule (edge c5dc342aac36b3a9b))).get 35 14 19 (by decide) c17a4889bdc6c352c

theorem s67r1t2 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 1 2) 35 :=
  SingleCatalog.placed _ c5dc342aac36b3a9b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c3f296e2c7efe5a27) (by decide)

theorem c57d4b430a4cbcf9c : Universal (edge cd83380b4c4e61be4) 23 :=
  combine_pieces cd83380b4c4e61be4 c9043d86712a37355 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @c8c021c542ef23024) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c3e1dd2efe1495da9 : Rule (edge c8ee3f1bb375504e4) :=
  labelled_rule c8ee3f1bb375504e4 c506505ea77394bb5 cd83380b4c4e61be4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c57d4b430a4cbcf9c) (by decide) (by decide)

theorem cb9b28c277ce654b5 : Universal (edge c8ee3f1bb375504e4) 37 :=
  ScoreSeed.by_scores ([cb623590152ec9d48, c3e1dd2efe1495da9, cdd631efb0b7619b6] : List (Rule (edge c8ee3f1bb375504e4))).get 37 15 19 (by decide) c04e00551164ce0bf

theorem s67r2t2 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 2 2) 37 :=
  SingleCatalog.placed _ c8ee3f1bb375504e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cb9b28c277ce654b5) (by decide)

theorem c88a406b20c2481d8 : Universal (edge c6bc90ec8339ea664) 21 :=
  combine_pieces c6bc90ec8339ea664 ce5221e430569be44 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c55ee2091fa03103e) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c27db34edae0661c1 : Rule (edge ca26888db24acff55) :=
  labelled_rule ca26888db24acff55 c506505ea77394bb5 c6bc90ec8339ea664 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c88a406b20c2481d8) (by decide) (by decide)

theorem c6be804ba9172ff4d : Universal (edge ca26888db24acff55) 35 :=
  ScoreSeed.by_scores ([c27db34edae0661c1, c0692eb603dfb58ef, ce10f4d94beacb8ff] : List (Rule (edge ca26888db24acff55))).get 35 14 19 (by decide) c717f7c6f0777e5c0

theorem s67r0t3 : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true 0 3) 35 :=
  SingleCatalog.placed _ ca26888db24acff55 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c6be804ba9172ff4d) (by decide)

theorem s67proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true r t)
    (29+2*r+2*t+s67cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cf15e88f92b5519f3) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s67cost r t)
  unfold s67cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s67r0t3 R ht
  exact s67tail r t _ (by omega) (by omega) R ht

noncomputable def s67 : SingleCatalog.Site :=
  ⟨"c16-206671665",cf15e88f92b5519f3,8,true,s67cost,1,s67cap,fun r t => by exact @s67proved r t⟩

def c888c9dac8e9fab0a : Rule (edge cf6361fa2e89ce4d3) :=
  labelled_rule cf6361fa2e89ce4d3 c506505ea77394bb5 c9c33b9788a640ec9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c543a5c704e1bc025) (by decide) (by decide)

theorem c51c46abe180869b0 : Universal (edge cf6361fa2e89ce4d3) 26 :=
  by_window ([cc6225512934d7aa9, c888c9dac8e9fab0a] : List (Rule (edge cf6361fa2e89ce4d3))).get 26 0 13 (by decide) (by decide)

def c99279eb6d7e9c11a : Rule (edge c736e5de7bf5def87) :=
  labelled_rule c736e5de7bf5def87 c506505ea77394bb5 c03b96ed15ef09e00 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cf3d10c4f8dceb4c7) (by decide) (by decide)

theorem c9970d5650967d5de : Universal (edge c736e5de7bf5def87) 28 :=
  by_window ([c5485aef95fa54e0d, c99279eb6d7e9c11a] : List (Rule (edge c736e5de7bf5def87))).get 28 0 13 (by decide) (by decide)

def c2af25600f7f48bba : Rule (edge c508ef5de181245cf) :=
  labelled_rule c508ef5de181245cf c506505ea77394bb5 c99ec888d230ca46a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca0123560860aefe7) (by decide) (by decide)

theorem c5ffc61b33a37f1e6 : Universal (edge c508ef5de181245cf) 30 :=
  by_window ([c2af25600f7f48bba, cf4bb643092ead262] : List (Rule (edge c508ef5de181245cf))).get 30 0 13 (by decide) (by decide)

def c971748304b3e1fd2 : Rule (edge caa1e7bba691f5d54) :=
  labelled_rule caa1e7bba691f5d54 c506505ea77394bb5 c1f27896f3c66546e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c85eb7aa913a94242) (by decide) (by decide)

theorem c40fd080b30bb8b55 : Universal (edge caa1e7bba691f5d54) 32 :=
  by_window ([c971748304b3e1fd2, c9d121c7a051ebd51] : List (Rule (edge caa1e7bba691f5d54))).get 32 0 13 (by decide) (by decide)

def cef2113505380d561 : Rule (edge cc96a71e095146f8c) :=
  labelled_rule cc96a71e095146f8c c506505ea77394bb5 ccb203109642ef823 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c77b249e566a637e7) (by decide) (by decide)

theorem cadb8d91bc74eb825 : Universal (edge cc96a71e095146f8c) 34 :=
  by_window ([cef2113505380d561, cc1e478995bdffffd] : List (Rule (edge cc96a71e095146f8c))).get 34 0 13 (by decide) (by decide)

theorem s78pruned (j e : ℕ) (small : 12+j<18) (enough : s78coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c27c6bcbce48e9d66) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd52e86a9d1c5c133 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @caf257f2f8946d2cf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf6361fa2e89ce4d3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c51c46abe180869b0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c736e5de7bf5def87 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c9970d5650967d5de) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c508ef5de181245cf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c5ffc61b33a37f1e6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caa1e7bba691f5d54 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c40fd080b30bb8b55) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc96a71e095146f8c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cadb8d91bc74eb825) (by omega)

theorem s78tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s78coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ccf619e0cc81a99f6)) (p:=9) (edge c27c6bcbce48e9d66) {0} 3 ⟨s78labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c27c6bcbce48e9d66) {0} (by exact @c9483eb1c4381deaf)
    (by omega) (by decide) (fun h => by exact @s78pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c04ee1d9cdd822ebc : Universal (edge c90251641c63f1fff) 18 :=
  by_window ([cae8fe31781f0c7b7, cab326c804ea28fc0, c1f2b8ca05bd2d16b] : List (Rule (edge c90251641c63f1fff))).get 18 0 9 (by decide) (by decide)

def cd243007d34c236b5 : Rule (edge c51dbb22147c9b59f) :=
  labelled_rule c51dbb22147c9b59f c506505ea77394bb5 c90251641c63f1fff ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c04ee1d9cdd822ebc) (by decide) (by decide)

theorem ce3198bb3b940a40e : Universal (edge c51dbb22147c9b59f) 20 :=
  by_window ([c57c145b5890dbd08, c7a902af6bcf09228, cd243007d34c236b5] : List (Rule (edge c51dbb22147c9b59f))).get 20 0 10 (by decide) (by decide)

def c59b9c111f2d891b5 : Rule (edge c4530471bdb61336a) :=
  labelled_rule c4530471bdb61336a c506505ea77394bb5 c51dbb22147c9b59f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce3198bb3b940a40e) (by decide) (by decide)

theorem c545fde627d3e0e44 : Universal (edge c4530471bdb61336a) 24 :=
  by_window ([c498d16cd30c510ed, c59b9c111f2d891b5, c46e1465b0db06fb0] : List (Rule (edge c4530471bdb61336a))).get 24 0 12 (by decide) (by decide)

def c09e960787aa57ece : Rule (edge ccf619e0cc81a99f6) :=
  labelled_rule ccf619e0cc81a99f6 c506505ea77394bb5 c4530471bdb61336a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c545fde627d3e0e44) (by decide) (by decide)

theorem c6e3ea095bf4310f4 : Universal (edge ccf619e0cc81a99f6) 29 :=
  by_window ([ccb7859f6629b0945, c09e960787aa57ece] : List (Rule (edge ccf619e0cc81a99f6))).get 29 0 14 (by decide) (by decide)

theorem s78r0t0 : Universal (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true 0 0) 29 :=
  SingleCatalog.placed _ ccf619e0cc81a99f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c6e3ea095bf4310f4) (by decide)

def ccbc579a593760886 : Rule (edge caaf9a0539925354f) :=
  labelled_rule caaf9a0539925354f c506505ea77394bb5 c614ffa999f958e97 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cb9408fd805576415) (by decide) (by decide)

theorem c66796cccd894e3b1 : Universal (edge caaf9a0539925354f) 27 :=
  by_window ([c3422708a6b49300f, cd87386dac6e1ecad, ccbc579a593760886] : List (Rule (edge caaf9a0539925354f))).get 27 0 11 (by decide) (by decide)

def ced338f8c8703fdca : Rule (edge c818c729e5627a693) :=
  labelled_rule c818c729e5627a693 c506505ea77394bb5 caaf9a0539925354f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c66796cccd894e3b1) (by decide) (by decide)

theorem cc4d0048ed8796f32 : Universal (edge c818c729e5627a693) 31 :=
  by_window ([cee215ec394ebd702, ced338f8c8703fdca, c6832239b9693e2e7] : List (Rule (edge c818c729e5627a693))).get 31 0 13 (by decide) (by decide)

theorem s78r1t0 : Universal (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c818c729e5627a693 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc4d0048ed8796f32) (by decide)

def c965ab6720a059753 : Rule (edge c1bacb40f0e5a7152) :=
  labelled_rule c1bacb40f0e5a7152 c333a878e83ea8d96 c9c33b9788a640ec9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c543a5c704e1bc025) (by decide) (by decide)

theorem c8ae1dbbbf34d5d5f : Universal (edge c1bacb40f0e5a7152) 31 :=
  by_window ([ce3979374f3c0d234, c965ab6720a059753] : List (Rule (edge c1bacb40f0e5a7152))).get 31 3 13 (by decide) (by decide)

theorem s78r0t1 : Universal (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c1bacb40f0e5a7152 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c8ae1dbbbf34d5d5f) (by decide)

theorem s78proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true r t)
    (29+2*r+2*t+s78cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ccf619e0cc81a99f6) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s78cost r t)
  unfold s78cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s78r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s78r1t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s78r0t1 R ht
  exact s78tail r t _ (by omega) (by omega) R ht

noncomputable def s78 : SingleCatalog.Site :=
  ⟨"c16-224002110",ccf619e0cc81a99f6,9,true,s78cost,1,s78cap,fun r t => by exact @s78proved r t⟩

theorem s86tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s86coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c68d329514013e093)) (p:=9) (edge c2c22269a4799bb61) {0} 3 ⟨s86labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c2c22269a4799bb61) {0} (by exact @c4f596d80c979de66)
    (by omega) (by decide) (fun h => by exact @s86pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s86r5t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 5 0) 39 :=
  SingleCatalog.placed _ cd439f3a7961c5219 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ca52880e816db2691) (by decide)

noncomputable def c9e5c06cd357b1965 : PortOrder.Rule (edge c9e1bc6d81313b58c) :=
  PortOrder.labelled c9e1bc6d81313b58c (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc09d1b740848fc96 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cc09d1b740848fc96 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c65654cd724895b96) (by exact @c7227043c9b76d235))
    c7d86d9835120994b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9e1bc6d81313b58c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cc09d1b740848fc96 c506505ea77394bb5) p)) (c7d86d9835120994b e.1) (c7d86d9835120994b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd18f5827903146c0 : Universal (edge c9e1bc6d81313b58c) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9e1bc6d81313b58c))).get ([c9e5c06cd357b1965, ce563c6fb1fc0955d] : List (PortOrder.Rule (edge c9e1bc6d81313b58c))).get 41 20 (by decide) (by decide) (by decide)

theorem s86r6t0 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 6 0) 41 :=
  SingleCatalog.placed _ c9e1bc6d81313b58c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cd18f5827903146c0) (by decide)

theorem cceec7ed8c206eac6 : Universal (edge c56d12f4b9f7cd798) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c56d12f4b9f7cd798))).get ([c31b3dbd7e76c4ed2, c1ba4745db05a2478] : List (PortOrder.Rule (edge c56d12f4b9f7cd798))).get 39 19 (by decide) (by decide) (by decide)

theorem s86r4t1 : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true 4 1) 39 :=
  SingleCatalog.placed _ c56d12f4b9f7cd798 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cceec7ed8c206eac6) (by decide)

theorem s86proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c68d329514013e093) 9 true r t)
    (29+2*r+2*t+s86cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c68d329514013e093) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s86cost r t)
  unfold s86cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s86r0t3 R ht
  exact s86tail r t _ (by omega) (by omega) R ht

noncomputable def s86 : SingleCatalog.Site :=
  ⟨"c16-226807520",c68d329514013e093,9,true,s86cost,0,s86cap,fun r t => by exact @s86proved r t⟩

theorem c81fceb1dbdb38c5b : Universal (edge c4f158a2218526207) 29 :=
  ScoreSeed.by_scores ([cf4f28198b200a4fc, caa7a2f0f86b1b9ec] : List (Rule (edge c4f158a2218526207))).get 29 12 17 (by decide) c3562c36e4b4f7ce9

theorem s103r0t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c4f158a2218526207 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c81fceb1dbdb38c5b) (by decide)

theorem c400a5ec8aa718e15 : Universal (edge c71d6961cfbeedf48) 20 :=
  combine_pieces c71d6961cfbeedf48 c99c05e9b956d61de c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 6 (by exact @c50b966517a87b9a2) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cf20e07eb971c99c5 : Rule (edge c72a7c788dec16406) :=
  labelled_rule c72a7c788dec16406 c506505ea77394bb5 c71d6961cfbeedf48 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c400a5ec8aa718e15) (by decide) (by decide)

theorem c33dfbca2c1d5887e : Universal (edge c72a7c788dec16406) 31 :=
  ScoreSeed.by_scores ([cdf76f36f299cfc82, cb842f6cf333a3a1b, cf20e07eb971c99c5] : List (Rule (edge c72a7c788dec16406))).get 31 13 17 (by decide) c82d1dcdc482784c1

theorem s103r1t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c72a7c788dec16406 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c33dfbca2c1d5887e) (by decide)

def c44399a1c012017eb : Rule (edge cf78f6467ac8da5c1) :=
  labelled_rule cf78f6467ac8da5c1 c506505ea77394bb5 c7b2bc37d1ce531d8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 31 (by exact @c7227043c9b76d235) (by exact @c9641290630a630dc) (by decide) (by decide)

theorem c2f3867a886b8f879 : Universal (edge cf78f6467ac8da5c1) 33 :=
  ScoreSeed.by_scores ([ca08aa3e824acb792, c990599dca7a845aa, c44399a1c012017eb] : List (Rule (edge cf78f6467ac8da5c1))).get 33 14 19 (by decide) c3a8d4b52ce7c866a

theorem s103r2t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 2 0) 33 :=
  SingleCatalog.placed _ cf78f6467ac8da5c1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c2f3867a886b8f879) (by decide)

def c363f4421a039a17e : Rule (edge c1bc9241ba17828aa) :=
  labelled_rule c1bc9241ba17828aa c506505ea77394bb5 c0ce32d9a0da1e5e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c2348f40d315ca421) (by decide) (by decide)

theorem ca18b7848e052e1f7 : Universal (edge c1bc9241ba17828aa) 36 :=
  ScoreSeed.by_scores ([cffa12d20a5659db8, c363f4421a039a17e] : List (Rule (edge c1bc9241ba17828aa))).get 36 16 21 (by decide) cbe82d94b6be95f35

theorem s103r3t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 3 0) 36 :=
  SingleCatalog.placed _ c1bc9241ba17828aa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ca18b7848e052e1f7) (by decide)

theorem c23957303cff5386d : Universal (edge c6c34c413154117fd) 38 :=
  PortOrder.by_crossing ([c3c8c19bf994028bd] : List (Rule (edge c6c34c413154117fd))).get ([c2ec071a114edc78c, cee7c1e2fe4cae2db] : List (PortOrder.Rule (edge c6c34c413154117fd))).get 38 19 (by decide) (by decide) (by decide)

theorem s103r4t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 4 0) 38 :=
  SingleCatalog.placed _ c6c34c413154117fd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c23957303cff5386d) (by decide)

def c6fa7f1a760bf5a5a : Rule (edge c93c54d46b2f9fd46) :=
  labelled_rule c93c54d46b2f9fd46 c5786da4ce3799f8e c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @cbea04fb4b14fcdc8) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def c6f80858ab157e49e : PortOrder.Rule (edge c93c54d46b2f9fd46) :=
  PortOrder.labelled c93c54d46b2f9fd46 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 19 0) (PortOrder.four 0 20 19 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7d02e1e1eabbd847 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c7d02e1e1eabbd847 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c127218f18a8302b2) (by exact @c7227043c9b76d235))
    cf27dacf65537c411 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c93c54d46b2f9fd46.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c7d02e1e1eabbd847 c506505ea77394bb5) p)) (cf27dacf65537c411 e.1) (cf27dacf65537c411 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd7ee5fa8f870ed52 : Universal (edge c93c54d46b2f9fd46) 40 :=
  PortOrder.by_crossing ([c6fa7f1a760bf5a5a] : List (Rule (edge c93c54d46b2f9fd46))).get ([c6f80858ab157e49e, ceba5a224670d4b0f] : List (PortOrder.Rule (edge c93c54d46b2f9fd46))).get 40 20 (by decide) (by decide) (by decide)

theorem s103r5t0 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 5 0) 40 :=
  SingleCatalog.placed _ c93c54d46b2f9fd46 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd7ee5fa8f870ed52) (by decide)

theorem c86098be446d66227 : Universal (edge c8081107b33515ca1) 19 :=
  combine_pieces c8081107b33515ca1 c3db6b6dee3ad21ea c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @ce2a954684a689a4f) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c5eac1c35232f16dc : Rule (edge c74997b307d6a69c3) :=
  labelled_rule c74997b307d6a69c3 c506505ea77394bb5 c8081107b33515ca1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c86098be446d66227) (by decide) (by decide)

theorem c9fd7c785679715d3 : Universal (edge c74997b307d6a69c3) 31 :=
  ScoreSeed.by_scores ([cdbe8d8cb1f3dde3e, c53ce1cef892a400d, c5eac1c35232f16dc] : List (Rule (edge c74997b307d6a69c3))).get 31 13 17 (by decide) c1a6619342f50dfac

theorem s103r0t1 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 0 1) 31 :=
  SingleCatalog.placed _ c74997b307d6a69c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9fd7c785679715d3) (by decide)

def c62e7f7b529c57d31 : Rule (edge c26894e04b8744ef7) :=
  labelled_rule c26894e04b8744ef7 c506505ea77394bb5 c5c284ce6d01ebc9d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 31 (by exact @c7227043c9b76d235) (by exact @c9eb0e7463992c521) (by decide) (by decide)

theorem c299fd11bb40d5f0b : Universal (edge c26894e04b8744ef7) 33 :=
  ScoreSeed.by_scores ([c63ec0cf612ad096d, c42755164f2e30317, c62e7f7b529c57d31] : List (Rule (edge c26894e04b8744ef7))).get 33 14 18 (by decide) c63258706d0bf3762

theorem s103r1t1 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 1 1) 33 :=
  SingleCatalog.placed _ c26894e04b8744ef7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c299fd11bb40d5f0b) (by decide)

theorem cf551355d18c86d17 : Universal (edge c05cbf76e93071ce7) 22 :=
  combine_pieces c05cbf76e93071ce7 c33ebf6ed8d26fa27 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c1e277d4e02e8df68) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c1d1b5ebc8211d74d : Rule (edge c12c874663d71969b) :=
  labelled_rule c12c874663d71969b c506505ea77394bb5 c05cbf76e93071ce7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf551355d18c86d17) (by decide) (by decide)

theorem cec01c95e9d99dc46 : Universal (edge c12c874663d71969b) 35 :=
  ScoreSeed.by_scores ([c8efb7170d4229896, cb405391f0a1b0606, c1d1b5ebc8211d74d] : List (Rule (edge c12c874663d71969b))).get 35 15 20 (by decide) cd1d0232039f56105

theorem s103r2t1 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 2 1) 35 :=
  SingleCatalog.placed _ c12c874663d71969b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cec01c95e9d99dc46) (by decide)

theorem c150e57793c3e4dd4 : Universal (edge c5c42811329a4e7a3) 22 :=
  by_window ([c89ed2891dc57d93b, cef21ccf7a76f4cca] : List (Rule (edge c5c42811329a4e7a3))).get 22 11 0 (by decide) (by decide)

theorem c75a858792cc0c54d : Universal (edge c19259c854a8ee57b) 22 :=
  combine_pieces c19259c854a8ee57b c5c42811329a4e7a3 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c150e57793c3e4dd4) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c6b8ab92517115daf : Rule (edge c7012271704411f93) :=
  labelled_rule c7012271704411f93 c506505ea77394bb5 c19259c854a8ee57b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c75a858792cc0c54d) (by decide) (by decide)

theorem c291ee0e297788468 : Universal (edge c7012271704411f93) 37 :=
  ScoreSeed.by_scores ([ca42cfacf12982f15, c6b8ab92517115daf] : List (Rule (edge c7012271704411f93))).get 37 16 21 (by decide) ca0de7d67038e908a

theorem s103r3t1 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 3 1) 37 :=
  SingleCatalog.placed _ c7012271704411f93 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c291ee0e297788468) (by decide)

theorem c2a6378529e1612d2 : Universal (edge c2ef55b3c199ed161) 22 :=
  combine_pieces c2ef55b3c199ed161 ca1fcdb857dfc9e5b cb5581dd5a5477c77 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c12b44061f22b90ea) (by exact @cfbd4e2a6dc68c2ae) (by decide) (by decide)

def cae64b7b68b296120 : Rule (edge c608b6df605cb3aa6) :=
  labelled_rule c608b6df605cb3aa6 c2ef55b3c199ed161 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c2a6378529e1612d2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc6b49d6ed917eead : Universal (edge c5b7cfc18e0c8a2d2) 18 :=
  LeafCertificates.relabel c5b7cfc18e0c8a2d2 c80f6c1266ccd8b63 ([5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @c6f396ed85fb65a54) (by decide)

noncomputable def c7f2506f4781646e3 : PortOrder.Rule (edge c608b6df605cb3aa6) :=
  PortOrder.labelled c608b6df605cb3aa6 (PortOrder.four 0 4 15 0) (PortOrder.four 0 6 18 0) (PortOrder.four 0 21 18 0)
    (PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c5b7cfc18e0c8a2d2 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c39922b1b82fd3bdd c5b7cfc18e0c8a2d2 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c066a270a282d42d0) (by exact @cc6b49d6ed917eead) (by exact @c7227043c9b76d235))
    c013a9a2914c7ac34 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c608b6df605cb3aa6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c39922b1b82fd3bdd c5b7cfc18e0c8a2d2 c506505ea77394bb5) p)) (c013a9a2914c7ac34 e.1) (c013a9a2914c7ac34 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5fde357fe9c4cfac : Universal (edge c888d2fed73d58112) 19 :=
  combine_pieces c888d2fed73d58112 ca1fcdb857dfc9e5b cae44a7f27cdab4cf ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 8 (by exact @c12b44061f22b90ea) (by exact @ca6fc69eb2a5240a9) (by decide) (by decide)

noncomputable def c343affbeee853be6 : PortOrder.Rule (edge c608b6df605cb3aa6) :=
  PortOrder.labelled c608b6df605cb3aa6 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 19 0) (PortOrder.four 0 20 19 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c888d2fed73d58112 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c888d2fed73d58112 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c5fde357fe9c4cfac) (by exact @c7227043c9b76d235))
    cf27dacf65537c411 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c608b6df605cb3aa6.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c888d2fed73d58112 c506505ea77394bb5) p)) (cf27dacf65537c411 e.1) (cf27dacf65537c411 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7fb59b25a5f14c25 : Universal (edge c608b6df605cb3aa6) 39 :=
  PortOrder.by_crossing ([cae64b7b68b296120] : List (Rule (edge c608b6df605cb3aa6))).get ([c7f2506f4781646e3, c680eb576b03073eb, c27f18348c4b0f006, c343affbeee853be6] : List (PortOrder.Rule (edge c608b6df605cb3aa6))).get 39 19 (by decide) (by decide) (by decide)

theorem s103r4t1 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 4 1) 39 :=
  SingleCatalog.placed _ c608b6df605cb3aa6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c7fb59b25a5f14c25) (by decide)

def cbb00a03a42e6c1fb : Rule (edge cd1a17486f676406e) :=
  labelled_rule cd1a17486f676406e c506505ea77394bb5 c022ed55d371e8f4c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 31 (by exact @c7227043c9b76d235) (by exact @c8e87537ba13678c3) (by decide) (by decide)

theorem cb48cdd6a88a6c953 : Universal (edge cd1a17486f676406e) 33 :=
  ScoreSeed.by_scores ([cb6d4c2b42222e9f4, c24e26ea5f834441e, cbb00a03a42e6c1fb] : List (Rule (edge cd1a17486f676406e))).get 33 14 18 (by decide) c2daa248852d3771f

theorem s103r0t2 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 0 2) 33 :=
  SingleCatalog.placed _ cd1a17486f676406e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cb48cdd6a88a6c953) (by decide)

theorem c8f15b6412854fafd : Universal (edge c799d8e9e856c78c3) 21 :=
  ScoreSeed.by_scores ([cc3144d41e1990a09, c014df603cab7244e, cca7921ea81d6bb55, cef8c8cfd4da7140e] : List (Rule (edge c799d8e9e856c78c3))).get 21 10 14 (by decide) (PortOrder.turn_middle (D:=edge c799d8e9e856c78c3) (E:=edge ca1cbb52373c0ec21) (by decide) cadf909d30b3ef30d (by decide))

theorem cc74441cc8594c85c : Universal (edge c4966ebbab26d92df) 21 :=
  combine_pieces c4966ebbab26d92df c799d8e9e856c78c3 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @c8f15b6412854fafd) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c40bbb4f5dedece5f : Rule (edge c5c94486b2743cac6) :=
  labelled_rule c5c94486b2743cac6 c506505ea77394bb5 c4966ebbab26d92df ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc74441cc8594c85c) (by decide) (by decide)

theorem c2df2d66d57370178 : Universal (edge c5c94486b2743cac6) 35 :=
  ScoreSeed.by_scores ([c88d68a0bbc27963c, c40bbb4f5dedece5f] : List (Rule (edge c5c94486b2743cac6))).get 35 15 20 (by decide) cea70d87556b6f89d

theorem s103r1t2 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 1 2) 35 :=
  SingleCatalog.placed _ c5c94486b2743cac6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c2df2d66d57370178) (by decide)

theorem c98e0888264d4edb4 : Universal (edge c95f389e3dcbdc900) 22 :=
  by_window ([cf870b4e9ce2f2cbb, c76bcd2e32d2143fa] : List (Rule (edge c95f389e3dcbdc900))).get 22 11 0 (by decide) (by decide)

theorem c4e465ed6bbeb8176 : Universal (edge c1d9950a2819c3065) 22 :=
  combine_pieces c1d9950a2819c3065 c95f389e3dcbdc900 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c98e0888264d4edb4) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cffd2b87e00bb8000 : Rule (edge c01584f1fd4c683eb) :=
  labelled_rule c01584f1fd4c683eb c506505ea77394bb5 c1d9950a2819c3065 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4e465ed6bbeb8176) (by decide) (by decide)

theorem ca5b00c54e6850e10 : Universal (edge c01584f1fd4c683eb) 37 :=
  ScoreSeed.by_scores ([c35af6434b2881898, cffd2b87e00bb8000] : List (Rule (edge c01584f1fd4c683eb))).get 37 16 21 (by decide) c38ab60a5c4df0770

theorem s103r2t2 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 2 2) 37 :=
  SingleCatalog.placed _ c01584f1fd4c683eb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @ca5b00c54e6850e10) (by decide)

theorem cbd90f8fa32e8358e : Universal (edge ce494e17bbd861b2e) 21 :=
  ScoreSeed.by_scores ([cff0b378f535ad6ac, cdd216817c9609094, c00b85fcd1260b905, c7cc6b3d47ce436b0] : List (Rule (edge ce494e17bbd861b2e))).get 21 10 14 (by decide) (PortOrder.turn_middle (D:=edge ce494e17bbd861b2e) (E:=edge c8eb08699f4cae51f) (by decide) c01f2ca5501ee84ab (by decide))

theorem c63d5a4e8e21e8636 : Universal (edge c02f456e02e7e3be2) 21 :=
  combine_pieces c02f456e02e7e3be2 ce494e17bbd861b2e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @cbd90f8fa32e8358e) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c0e34a956e0a0c002 : Rule (edge c284a3ebc60b126da) :=
  labelled_rule c284a3ebc60b126da c506505ea77394bb5 c02f456e02e7e3be2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c63d5a4e8e21e8636) (by decide) (by decide)

theorem ca67ea4234be7f938 : Universal (edge c284a3ebc60b126da) 35 :=
  ScoreSeed.by_scores ([c62893980ea72b952, c0e34a956e0a0c002] : List (Rule (edge c284a3ebc60b126da))).get 35 15 20 (by decide) c3a79921b34e14f2a

theorem s103r0t3 : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false 0 3) 35 :=
  SingleCatalog.placed _ c284a3ebc60b126da (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @ca67ea4234be7f938) (by decide)

theorem s103proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c4f158a2218526207) 2 false r t)
    (29+2*r+2*t+s103cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c4f158a2218526207) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s103cost r t)
  unfold s103cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s103r0t3 R ht
  exact s103tail r t _ (by omega) (by omega) R ht

noncomputable def s103 : SingleCatalog.Site :=
  ⟨"c16-327277336",c4f158a2218526207,2,false,s103cost,1,s103cap,fun r t => by exact @s103proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

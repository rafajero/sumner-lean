import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s18r6t0 : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true 6 0) 41 :=
  SingleCatalog.placed _ c780109b73ff0f0d0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cf0b72f9edcd3e21d) (by decide)

theorem s18proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true r t)
    (29+2*r+2*t+s18cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c32d6cf5ecb249391) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s18cost r t)
  unfold s18cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s18r0t3 R ht
  exact s18tail r t _ (by omega) (by omega) R ht

noncomputable def s18 : SingleCatalog.Site :=
  ⟨"c16-028564424",c32d6cf5ecb249391,6,true,s18cost,0,s18cap,fun r t => by exact @s18proved r t⟩

theorem s66pruned (j e : ℕ) (small : 12+j<22) (enough : s66coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c636f4c9ca02a77ed) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca5c1abfaf4d6934d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c9e737227b8beab7a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9cff99eb72d2ba15 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c705581a2b444611c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c92bf3bf4e741d02f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd93393b0a7aedae5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2334b79d0a71fe0c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ca1825ae1761c62dd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c00e1701ce8e9c6b8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cbc594700df488831) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac86e9cb0005fbd9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c7c0eb73d163e0cbf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c66793f44eb0a246f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf4a0169d9306cce5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6c1ad6df8939650b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb4e9c2090801b247) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd9805a6cfb41e1eb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6591c73819259b41) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c914bbc9e85c7e057 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce914cf39f732f48e) (by omega)

theorem s66tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s66coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c2b30ac6118967297)) (p:=8) (edge c636f4c9ca02a77ed) {7} 3 ⟨s66labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c636f4c9ca02a77ed) {7} (by exact @ce5ce62fe9a40ba57)
    (by omega) (by decide) (fun h => by exact @s66pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cf6c02245d384a498 : Universal (edge c862827ba85db849c) 31 :=
  ScoreSeed.by_scores ([c390d7a7e1a69d24f, c97d342b42e32ef3b] : List (Rule (edge c862827ba85db849c))).get 31 12 19 (by decide) (PortOrder.turn_middle (D:=edge c862827ba85db849c) (E:=edge c6969f009e88314c5) (by decide) cb7e9c05900795aa7 (by decide))

theorem s66r1t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c862827ba85db849c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cf6c02245d384a498) (by decide)

theorem ccf0059af79840ac6 : Universal (edge cfd1bcff24164a5bd) 33 :=
  ScoreSeed.by_scores ([ca953eb73022da7e5, c09e0a722fa0d1120, c19ae02aeb29181dc] : List (Rule (edge cfd1bcff24164a5bd))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge cfd1bcff24164a5bd) (E:=edge cbb952d0bdb2124c8) (by decide) c06004cb9949396ec (by decide))

theorem s66r2t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cfd1bcff24164a5bd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ccf0059af79840ac6) (by decide)

theorem c802f62007b595e0d : Universal (edge cf444714d7427b2cd) 35 :=
  ScoreSeed.by_scores ([cd27ecf0a48dba680, c59623d41eeef7d01, c2d5cba18841b57e9, ca967f858cd5047ba] : List (Rule (edge cf444714d7427b2cd))).get 35 14 19 (by decide) (PortOrder.turn_middle (D:=edge cf444714d7427b2cd) (E:=edge c0657a0b8e3cc7966) (by decide) c6827e4217fc1d5ea (by decide))

theorem s66r3t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 3 0) 35 :=
  SingleCatalog.placed _ cf444714d7427b2cd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c802f62007b595e0d) (by decide)

theorem c3f6c8d19d2dfe13e : Universal (edge c9aa4423656a271b2) 24 :=
  combine_pieces c9aa4423656a271b2 c6e400a64c2349b05 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @c0b106ae2659b1d04) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c7ffe353c7eb3d261 : Rule (edge ce9c6d8355c729772) :=
  labelled_rule ce9c6d8355c729772 c506505ea77394bb5 c9aa4423656a271b2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3f6c8d19d2dfe13e) (by decide) (by decide)

theorem cde6a5047ee5fdd69 : Universal (edge ce9c6d8355c729772) 37 :=
  ScoreSeed.by_scores ([c9c729c8a390bbef6, c7ffe353c7eb3d261, c86493ac68961a3eb, c00c1026761853b25] : List (Rule (edge ce9c6d8355c729772))).get 37 15 19 (by decide) (PortOrder.turn_middle (D:=edge ce9c6d8355c729772) (E:=edge c4ce67210332274a4) (by decide) c15e008e9d80b0b41 (by decide))

theorem s66r4t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 4 0) 37 :=
  SingleCatalog.placed _ ce9c6d8355c729772 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cde6a5047ee5fdd69) (by decide)

theorem c24e6ca6486ca45b7 : Universal (edge c23d7709ebc0ff6ac) 26 :=
  by_window ([c28209e122cdb759e, c033f93ffe76ae10d] : List (Rule (edge c23d7709ebc0ff6ac))).get 26 0 12 (by decide) (by decide)

theorem c7eb06dd234d4ae54 : Universal (edge c019d126e64fb463f) 26 :=
  combine_pieces c019d126e64fb463f c23d7709ebc0ff6ac c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @c24e6ca6486ca45b7) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c9fee3f8552f717cb : Rule (edge c70c0a15286025d90) :=
  labelled_rule c70c0a15286025d90 c506505ea77394bb5 c019d126e64fb463f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c7eb06dd234d4ae54) (by decide) (by decide)

theorem c4fa40bd8a24b5602 : Universal (edge c70c0a15286025d90) 39 :=
  ScoreSeed.by_scores ([cb187f4a1d5a9bd68, c9fee3f8552f717cb, caa27a2c25faa1ed2, c33ddf340e882923f] : List (Rule (edge c70c0a15286025d90))).get 39 16 19 (by decide) c357af7bf53c4accd

theorem s66r5t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 5 0) 39 :=
  SingleCatalog.placed _ c70c0a15286025d90 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c4fa40bd8a24b5602) (by decide)

theorem c1ca1233b28a67803 : Universal (edge c3523ec1b4b354321) 41 :=
  PortOrder.by_crossing ([ca554527b9d19dbbf] : List (Rule (edge c3523ec1b4b354321))).get ([c4c17d55769a1d3b1] : List (PortOrder.Rule (edge c3523ec1b4b354321))).get 41 20 (by decide) (by decide) (by decide)

theorem s66r6t0 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 6 0) 41 :=
  SingleCatalog.placed _ c3523ec1b4b354321 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c1ca1233b28a67803) (by decide)

theorem cc65f13e6128b35d9 : Universal (edge c253f31ce6ef0f941) 20 :=
  ScoreSeed.by_scores ([c23818831eefc48e9, c4719a0331bd82a52] : List (Rule (edge c253f31ce6ef0f941))).get 20 7 11 (by decide) (PortOrder.turn_middle (D:=edge c253f31ce6ef0f941) (E:=edge c36a0a3ba760bac47) (by decide) c1ff9c9f1045de6ed (by decide))

theorem cffaf1b1125ee569e : Universal (edge c2bc39b3ced6969db) 20 :=
  combine_pieces c2bc39b3ced6969db c253f31ce6ef0f941 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @cc65f13e6128b35d9) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c3d639b2fa9728ef4 : Rule (edge c6c50706399fda6c1) :=
  labelled_rule c6c50706399fda6c1 c506505ea77394bb5 c2bc39b3ced6969db ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cffaf1b1125ee569e) (by decide) (by decide)

theorem c01e9dded6591dced : Universal (edge c6c50706399fda6c1) 33 :=
  ScoreSeed.by_scores ([c43f29af570fcb6fd, c3d639b2fa9728ef4] : List (Rule (edge c6c50706399fda6c1))).get 33 13 19 (by decide) c7ef02d89d7fdce9c

theorem s66r1t1 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 1 1) 33 :=
  SingleCatalog.placed _ c6c50706399fda6c1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c01e9dded6591dced) (by decide)

theorem c809ba77342cdefbe : Universal (edge c01c10b7e4813b429) 22 :=
  ScoreSeed.by_scores ([cf707985890d2ff98, c19c51ceb70b95ba2, c3e8529869d8acde9] : List (Rule (edge c01c10b7e4813b429))).get 22 7 11 (by decide) (PortOrder.turn_middle (D:=edge c01c10b7e4813b429) (E:=edge ca53d2db5377b9f14) (by decide) c1e4a2bde428657ac (by decide))

theorem c333b0479a943a6d2 : Universal (edge cfbd4d7ad11343a7a) 22 :=
  combine_pieces cfbd4d7ad11343a7a c01c10b7e4813b429 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c809ba77342cdefbe) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c181e8c7a806017bc : Rule (edge c7bc2f5810a85cd04) :=
  labelled_rule c7bc2f5810a85cd04 c506505ea77394bb5 cfbd4d7ad11343a7a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c333b0479a943a6d2) (by decide) (by decide)

theorem cf64912630d0deaa2 : Universal (edge c7bc2f5810a85cd04) 35 :=
  ScoreSeed.by_scores ([c0a1e8c3044273a13, c181e8c7a806017bc, c8b85bfd1f47ffa63] : List (Rule (edge c7bc2f5810a85cd04))).get 35 14 19 (by decide) c391434b73f294695

theorem s66r2t1 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c7bc2f5810a85cd04 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cf64912630d0deaa2) (by decide)

theorem cb01acf0ca4fae36e : Universal (edge cd13bfad45b9c6932) 24 :=
  combine_pieces cd13bfad45b9c6932 c0abd93bae20e6637 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @c2addad96334cbbe1) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c052f9be6f675dcd2 : Rule (edge c54f10de3bfe272c1) :=
  labelled_rule c54f10de3bfe272c1 c506505ea77394bb5 cd13bfad45b9c6932 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cb01acf0ca4fae36e) (by decide) (by decide)

theorem c0a6d8482d38abaf1 : Universal (edge c54f10de3bfe272c1) 37 :=
  ScoreSeed.by_scores ([c618a97d57f034310, c052f9be6f675dcd2, c634961f292e29cf9] : List (Rule (edge c54f10de3bfe272c1))).get 37 15 19 (by decide) ccb25626855292216

theorem s66r3t1 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 3 1) 37 :=
  SingleCatalog.placed _ c54f10de3bfe272c1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c0a6d8482d38abaf1) (by decide)

def c12f2c6799255a9da : Rule (edge c56345f2aa93386eb) :=
  labelled_rule c56345f2aa93386eb c506505ea77394bb5 c80f6c1266ccd8b63 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c6f396ed85fb65a54) (by decide) (by decide)

theorem c8bd7587f94b3948a : Universal (edge c56345f2aa93386eb) 25 :=
  by_window ([c12f2c6799255a9da, c66fc13d68d4aca86] : List (Rule (edge c56345f2aa93386eb))).get 25 0 12 (by decide) (by decide)

theorem c7ce27bf756aafe52 : Universal (edge c249376165a6f315c) 25 :=
  combine_pieces c249376165a6f315c c56345f2aa93386eb c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c8bd7587f94b3948a) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c64602518143d652c : Rule (edge c3bbf7220ee15116a) :=
  labelled_rule c3bbf7220ee15116a c506505ea77394bb5 c249376165a6f315c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c7ce27bf756aafe52) (by decide) (by decide)

theorem c150d1184f8638e09 : Universal (edge c3bbf7220ee15116a) 39 :=
  ScoreSeed.by_scores ([ca793780dd74084dd, c64602518143d652c, cd67759b62e433a6b, c7b8d9fba39f6c195] : List (Rule (edge c3bbf7220ee15116a))).get 39 16 19 (by decide) c18d6e22e7c57e36d

theorem s66r4t1 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 4 1) 39 :=
  SingleCatalog.placed _ c3bbf7220ee15116a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c150d1184f8638e09) (by decide)

theorem s66r0t2 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 0 2) 34 :=
  SingleCatalog.placed _ c57a2910ef7332e22 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c717ea88037da1bdf) (by decide)

theorem c3aab7c369c735f0d : Universal (edge c5561cbb4f47e27f6) 22 :=
  combine_pieces c5561cbb4f47e27f6 ce607f6107a187d08 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c6cadb21668367e51) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c5993666f9eb6f191 : Rule (edge c8dc76cd033b805f6) :=
  labelled_rule c8dc76cd033b805f6 c506505ea77394bb5 c5561cbb4f47e27f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c3aab7c369c735f0d) (by decide) (by decide)

theorem c367c409f747ed06c : Universal (edge c8dc76cd033b805f6) 35 :=
  ScoreSeed.by_scores ([ca3660230671ceae7, c5993666f9eb6f191, c9ec430a53fecee4a] : List (Rule (edge c8dc76cd033b805f6))).get 35 14 19 (by decide) ce3a6043234bbd7e1

theorem s66r1t2 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 1 2) 35 :=
  SingleCatalog.placed _ c8dc76cd033b805f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c367c409f747ed06c) (by decide)

theorem c6d2fcbdb05a85dfc : Universal (edge cb8fe448ecfa5f0e8) 23 :=
  ScoreSeed.by_scores ([c17a3c85f6c0fea55, ce4c2a1526347efe6, c0e00d911536b4cee] : List (Rule (edge cb8fe448ecfa5f0e8))).get 23 6 11 (by decide) c3ea7f3e71bcc3c39

theorem c45ec5ed7c4f9b75b : Universal (edge cf47dd84a72dc847c) 23 :=
  combine_pieces cf47dd84a72dc847c cb8fe448ecfa5f0e8 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c6d2fcbdb05a85dfc) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cf7f31a90b62cbea3 : Rule (edge c3b86c31f4d9ef1b4) :=
  labelled_rule c3b86c31f4d9ef1b4 c506505ea77394bb5 cf47dd84a72dc847c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c45ec5ed7c4f9b75b) (by decide) (by decide)

theorem cf9898c20f2dc4e18 : Universal (edge c3b86c31f4d9ef1b4) 37 :=
  ScoreSeed.by_scores ([cdbfe4e0aeec0f050, cf7f31a90b62cbea3, c9049309b3b7d6d6a] : List (Rule (edge c3b86c31f4d9ef1b4))).get 37 15 19 (by decide) ce4598addb88148c0

theorem s66r2t2 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 2 2) 37 :=
  SingleCatalog.placed _ c3b86c31f4d9ef1b4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cf9898c20f2dc4e18) (by decide)

theorem c640fe9656c947482 : Universal (edge c39ba9d154ddb6f02) 22 :=
  ScoreSeed.by_scores ([c1c1f5698c4bec6e3, c7dfec49714862224, ceac617b5df68950f] : List (Rule (edge c39ba9d154ddb6f02))).get 22 6 11 (by decide) c2a4b897395bb7ec3

theorem c61c6662772c6d166 : Universal (edge c221c95df0b884d64) 22 :=
  combine_pieces c221c95df0b884d64 c39ba9d154ddb6f02 caa9b670edd814cb1 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 6 (by exact @c640fe9656c947482) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c3ce58774718516d3 : Rule (edge cb870b208b03000f2) :=
  labelled_rule cb870b208b03000f2 c506505ea77394bb5 c221c95df0b884d64 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c61c6662772c6d166) (by decide) (by decide)

theorem c23025b4820cb5e35 : Universal (edge cb870b208b03000f2) 35 :=
  ScoreSeed.by_scores ([cd509f85870b0e05d, c3ce58774718516d3, cc5841317edb07468] : List (Rule (edge cb870b208b03000f2))).get 35 14 19 (by decide) cc038ecca11efcae0

theorem s66r0t3 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 0 3) 35 :=
  SingleCatalog.placed _ cb870b208b03000f2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c23025b4820cb5e35) (by decide)

theorem s66proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true r t)
    (29+2*r+2*t+s66cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c2b30ac6118967297) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s66cost r t)
  unfold s66cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s66r0t3 R ht
  exact s66tail r t _ (by omega) (by omega) R ht

noncomputable def s66 : SingleCatalog.Site :=
  ⟨"c16-206671575",c2b30ac6118967297,8,true,s66cost,1,s66cap,fun r t => by exact @s66proved r t⟩

def cb354e90fe29457ad : Rule (edge c13c6521933b9566e) :=
  labelled_rule c13c6521933b9566e c506505ea77394bb5 c40d3c207d68a41ed ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c524a8785eb677746) (by decide) (by decide)

theorem c6a1de15452121607 : Universal (edge c13c6521933b9566e) 40 :=
  by_window ([cb354e90fe29457ad, cc58e16a6357f78ec] : List (Rule (edge c13c6521933b9566e))).get 40 0 20 (by decide) (by decide)

def cc9b69d0f43eb4da5 : Rule (edge c2dd5870dce388374) :=
  labelled_rule c2dd5870dce388374 c506505ea77394bb5 c211cb74a12104ae3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c592719299a031d1e) (by decide) (by decide)

theorem c5b36ceed76515c19 : Universal (edge c2dd5870dce388374) 42 :=
  by_window ([cc9b69d0f43eb4da5, cd3022455c714617a] : List (Rule (edge c2dd5870dce388374))).get 42 0 20 (by decide) (by decide)

theorem s73pruned (j e : ℕ) (small : 12+j<22) (enough : s73coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cd72cca997868fb26) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0cd89bf773dd9d39 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7f27ed01090332ef) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95f918821edce553 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9186d05b7b8d21ee) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6ba8c9ab6e1d4e33 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5a846fb797a26e48) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c75aec5f0167feba1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c58eeb4f5649667d5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8bc6cb1cfa4e9750 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cd1e424aa344c864f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c328e5bee3c94bb1a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c9f6be14550304b82) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfefa6d4dfddce3d1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c61b9542639bcc099) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c38ea988735662d51 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0a352ea4c51521d6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c13c6521933b9566e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6a1de15452121607) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2dd5870dce388374 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c5b36ceed76515c19) (by omega)

theorem s73tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s73coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge ce7f9193f32498573))) (p:=8) (edge cd72cca997868fb26) {7} 3 ⟨s73labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cd72cca997868fb26) {7} (by exact @c5696d96f5815e4cd)
    (by omega) (by decide) (fun h => by exact @s73pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c38f12ffad7e541b2 : Rule (edge ce7f9193f32498573) :=
  labelled_rule ce7f9193f32498573 c1311b02b427d3abf c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c8b5ab5f8ad273605) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb2d421ddace50bca : Universal (edge ce7f9193f32498573) 29 :=
  ScoreSeed.by_scores ([c38f12ffad7e541b2, c7dd76e658d34f1a7] : List (Rule (edge ce7f9193f32498573))).get 29 13 16 (by decide) cdd55779e2edea613

theorem s73r0t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 0 0) 29 :=
  SingleCatalog.placed _ ce7f9193f32498573 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb2d421ddace50bca) (by decide)

def cbe521b1d2cf18c09 : Rule (edge c66779e5e0f4ff59e) :=
  labelled_rule c66779e5e0f4ff59e c46f934690fb181a6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cb6423b9bbf7cb713) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6e0eea1af4fa98b2 : Universal (edge c66779e5e0f4ff59e) 31 :=
  ScoreSeed.by_scores ([cbe521b1d2cf18c09, c071d16a2625d2b9a] : List (Rule (edge c66779e5e0f4ff59e))).get 31 13 17 (by decide) cf2a68d3d6bf44611

theorem s73r1t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 1 0) 31 :=
  SingleCatalog.placed _ c66779e5e0f4ff59e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c6e0eea1af4fa98b2) (by decide)

def c318081b1f36c1dbf : Rule (edge cd686f8f18a1c9573) :=
  labelled_rule cd686f8f18a1c9573 c09d22fa34ed285f6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @ce6db544b7b181fab) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cca4079056b57f985 : Universal (edge cd686f8f18a1c9573) 33 :=
  ScoreSeed.by_scores ([cc806470882b06081, c318081b1f36c1dbf] : List (Rule (edge cd686f8f18a1c9573))).get 33 13 18 (by decide) cbfa54cdc4ca8e4ee

theorem s73r2t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 2 0) 33 :=
  SingleCatalog.placed _ cd686f8f18a1c9573 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cca4079056b57f985) (by decide)

def c823929b66aef1498 : Rule (edge cc693f716b7b3d562) :=
  labelled_rule cc693f716b7b3d562 c55e4825457383216 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c1a0eb090485c7dab) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c52c35978ff7cf56f : Rule (edge cc693f716b7b3d562) :=
  labelled_rule cc693f716b7b3d562 c4dfef25b281e9c46 c66fe8c4eedcf99b7 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    20 12 (by exact @cfe2e30b989809b2b) (by exact @c05e2d8f6662d9e7a) (by decide) (by decide)

theorem ce740dbf620959854 : Universal (edge cc693f716b7b3d562) 35 :=
  ScoreSeed.by_scores ([c09efd3b705e534d5, c823929b66aef1498, c52c35978ff7cf56f] : List (Rule (edge cc693f716b7b3d562))).get 35 15 19 (by decide) cc7d2bf666643b762

theorem s73r3t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 3 0) 35 :=
  SingleCatalog.placed _ cc693f716b7b3d562 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce740dbf620959854) (by decide)

theorem c556aa69ad11aae0b : Universal (edge c948fc83789ef9be2) 23 :=
  LeafCertificates.relabel c948fc83789ef9be2 cfbf69b5202b5b332 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @cbf7db7d1583dc7c9) (by decide)

def caa5a035234cc5872 : Rule (edge c08b82138f3729a2d) :=
  labelled_rule c08b82138f3729a2d c948fc83789ef9be2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @c556aa69ad11aae0b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c151fdeae4b51498f : Rule (edge c08b82138f3729a2d) :=
  labelled_rule c08b82138f3729a2d c4dfef25b281e9c46 c7fad7dbefe3c57fe ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    20 14 (by exact @cfe2e30b989809b2b) (by exact @c4e779bf0a02d3a83) (by decide) (by decide)

theorem c8457247adc25f8b8 : Universal (edge c08b82138f3729a2d) 37 :=
  ScoreSeed.by_scores ([cd44f9b20e4416fc8, caa5a035234cc5872, c151fdeae4b51498f] : List (Rule (edge c08b82138f3729a2d))).get 37 17 20 (by decide) cc8ffe8389ad49ba6

theorem s73r4t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 4 0) 37 :=
  SingleCatalog.placed _ c08b82138f3729a2d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c8457247adc25f8b8) (by decide)

def cad9fa2d0fd539477 : Rule (edge c0af564e6caffe664) :=
  labelled_rule c0af564e6caffe664 c2ebd5386e956ec47 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @cca4d428581ce00fc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cce56a32b6daba68e : Universal (edge c0af564e6caffe664) 26 :=
  by_window ([cad9fa2d0fd539477, c40652c3c64f08958] : List (Rule (edge c0af564e6caffe664))).get 26 10 0 (by decide) (by decide)

theorem ca8fd34eae2b08fe4 : Universal (edge c3d6f9611dc2bae75) 26 :=
  combine_pieces c3d6f9611dc2bae75 c0af564e6caffe664 ce7958b67b4d8b11b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @cce56a32b6daba68e) (by exact @c61f5e214561d07a1) (by decide) (by decide)

def ca651bc8897baad8c : Rule (edge ce761e72c79353292) :=
  labelled_rule ce761e72c79353292 c3d6f9611dc2bae75 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    26 0 (by exact @ca8fd34eae2b08fe4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf88e8737e6a4b6e0 : Rule (edge ce761e72c79353292) :=
  labelled_rule ce761e72c79353292 c169d4ae8820aa8a0 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    22 8 (by exact @c32cba084601eedfa) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cc86355536638968d : Rule (edge ce761e72c79353292) :=
  labelled_rule ce761e72c79353292 c4dfef25b281e9c46 c2173d6f991883e70 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    20 16 (by exact @cfe2e30b989809b2b) (by exact @c7296313d02fa6288) (by decide) (by decide)

theorem cfeeda15506f2a005 : Universal (edge ce761e72c79353292) 39 :=
  ScoreSeed.by_scores ([ca610bf53a09617e3, ca651bc8897baad8c, cf88e8737e6a4b6e0, cc86355536638968d] : List (Rule (edge ce761e72c79353292))).get 39 19 21 (by decide) cd74dd0c1bf019634

theorem s73r5t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 5 0) 39 :=
  SingleCatalog.placed _ ce761e72c79353292 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cfeeda15506f2a005) (by decide)

def c51fcfee542b7db42 : Rule (edge ccb456574491a9811) :=
  labelled_rule ccb456574491a9811 c4dfef25b281e9c46 c3e2bf66ed6b41059 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    20 18 (by exact @cfe2e30b989809b2b) (by exact @ce785ef0f05a6bdac) (by decide) (by decide)

theorem cb4040ee6b9c7828d : Universal (edge ccb456574491a9811) 41 :=
  PortOrder.by_crossing ([c51fcfee542b7db42] : List (Rule (edge ccb456574491a9811))).get ([cb893a59ae5e05e0c] : List (PortOrder.Rule (edge ccb456574491a9811))).get 41 20 (by decide) (by decide) (by decide)

theorem s73r6t0 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 6 0) 41 :=
  SingleCatalog.placed _ ccb456574491a9811 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cb4040ee6b9c7828d) (by decide)

def cf600353ab42c523a : Rule (edge c0fcb94e09562b017) :=
  labelled_rule c0fcb94e09562b017 cd67642bc2f4ac4fb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cd965920f98f767b3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9d9200cb5a397ffa : Universal (edge c0fcb94e09562b017) 31 :=
  ScoreSeed.by_scores ([cf600353ab42c523a, c8b5f5a0552336897] : List (Rule (edge c0fcb94e09562b017))).get 31 14 17 (by decide) c2e302c81117ce5d2

theorem s73r0t1 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 0 1) 31 :=
  SingleCatalog.placed _ c0fcb94e09562b017 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9d9200cb5a397ffa) (by decide)

def c54fd58e067b660a8 : Rule (edge c683cd59bd911dd8e) :=
  labelled_rule c683cd59bd911dd8e c1bbd5266966ce8aa c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @cb28f4bdff9891104) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0517c90314947f42 : Universal (edge c683cd59bd911dd8e) 33 :=
  ScoreSeed.by_scores ([c54fd58e067b660a8, ce894c6364f99a29e] : List (Rule (edge c683cd59bd911dd8e))).get 33 14 18 (by decide) ccbe2d66b148424b4

theorem s73r1t1 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 1 1) 33 :=
  SingleCatalog.placed _ c683cd59bd911dd8e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c0517c90314947f42) (by decide)

def c424c1d44ef7ad579 : Rule (edge c2695755549011152) :=
  labelled_rule c2695755549011152 cbc03659961525b4a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c3e51337cc0235fca) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c21dc403e357a85f7 : Universal (edge c2695755549011152) 35 :=
  ScoreSeed.by_scores ([c424c1d44ef7ad579, cabe2628e8321c17b] : List (Rule (edge c2695755549011152))).get 35 15 19 (by decide) c6b3476a589e5c2f8

theorem s73r2t1 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 2 1) 35 :=
  SingleCatalog.placed _ c2695755549011152 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c21dc403e357a85f7) (by decide)

theorem c015c97bbe061c068 : Universal (edge c8dd313b17afa5058) 22 :=
  LeafCertificates.relabel c8dd313b17afa5058 c684650f79d9fe958 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @cfea6bb76b074a334) (by decide)

def c40772d833576191f : Rule (edge c2cfecc2bf60f6fcb) :=
  labelled_rule c2cfecc2bf60f6fcb c8dd313b17afa5058 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c015c97bbe061c068) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9b1e7a6d2d230bda : Rule (edge c2cfecc2bf60f6fcb) :=
  labelled_rule c2cfecc2bf60f6fcb c4dfef25b281e9c46 c3adb420ef0525533 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    20 13 (by exact @cfe2e30b989809b2b) (by exact @c600e828d8f7722b9) (by decide) (by decide)

theorem c734affaaccc80427 : Universal (edge c2cfecc2bf60f6fcb) 37 :=
  ScoreSeed.by_scores ([c519217ca6d38400a, c40772d833576191f, c9b1e7a6d2d230bda] : List (Rule (edge c2cfecc2bf60f6fcb))).get 37 17 20 (by decide) c08b5da1d4e93f411

theorem s73r3t1 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 3 1) 37 :=
  SingleCatalog.placed _ c2cfecc2bf60f6fcb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c734affaaccc80427) (by decide)

theorem ca7db7897a1c8a86c : Universal (edge c8f0b1ad5f7a5addf) 18 :=
  combine_pieces c8f0b1ad5f7a5addf cd4a0136b831fb0f9 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c16be00a2c3604bee) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c304c40146c185738 : Rule (edge cd2f96a663d3a7174) :=
  labelled_rule cd2f96a663d3a7174 c8f0b1ad5f7a5addf c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @ca7db7897a1c8a86c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c02013f9db3466712 : Universal (edge cd2f96a663d3a7174) 25 :=
  by_window ([cab1cd31a758cec5f, c304c40146c185738] : List (Rule (edge cd2f96a663d3a7174))).get 25 10 0 (by decide) (by decide)

theorem c286935462ae72785 : Universal (edge c3d9bc0a28cc04ede) 25 :=
  combine_pieces c3d9bc0a28cc04ede cd2f96a663d3a7174 ce7958b67b4d8b11b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c02013f9db3466712) (by exact @c61f5e214561d07a1) (by decide) (by decide)

def ce499035e4ee9db47 : Rule (edge cc4a09b4c7c62542b) :=
  labelled_rule cc4a09b4c7c62542b c3d9bc0a28cc04ede c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    25 0 (by exact @c286935462ae72785) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8b5d8026e76ef1ff : Rule (edge cc4a09b4c7c62542b) :=
  labelled_rule cc4a09b4c7c62542b c4dfef25b281e9c46 c45878e41f39967e3 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    20 15 (by exact @cfe2e30b989809b2b) (by exact @c49039ac3cd01a810) (by decide) (by decide)

theorem c69592331bae86681 : Universal (edge c389ab5581acf01ff) 22 :=
  combine_pieces c389ab5581acf01ff c169d4ae8820aa8a0 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @c32cba084601eedfa) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce40251ae80e3e802 : Rule (edge cc4a09b4c7c62542b) :=
  labelled_rule cc4a09b4c7c62542b c389ab5581acf01ff c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @c69592331bae86681) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ca55d9d5bf40e9c34 : Universal (edge cc4a09b4c7c62542b) 39 :=
  ScoreSeed.by_scores ([c1b58009603b1f4a7, ce499035e4ee9db47, c8b5d8026e76ef1ff, ce40251ae80e3e802] : List (Rule (edge cc4a09b4c7c62542b))).get 39 19 21 (by decide) c8d80f7d04eb62c5d

theorem s73r4t1 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 4 1) 39 :=
  SingleCatalog.placed _ cc4a09b4c7c62542b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ca55d9d5bf40e9c34) (by decide)

theorem c13849ad9bf1f0944 : Universal (edge c15157292387a873b) 19 :=
  LeafCertificates.relabel c15157292387a873b c2f04a5a315b43cc7 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16]).get true (by decide) (by decide) (by exact @ce110ea31484fc620) (by decide)

def c35edd45ac68a64b3 : Rule (edge c7fee665498fca865) :=
  labelled_rule c7fee665498fca865 c15157292387a873b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c13849ad9bf1f0944) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c57e241d1e2763662 : Universal (edge c7fee665498fca865) 33 :=
  ScoreSeed.by_scores ([c35edd45ac68a64b3, c5b82fbe0336fa742] : List (Rule (edge c7fee665498fca865))).get 33 14 18 (by decide) c5e44fc36a7daa613

theorem s73r0t2 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 0 2) 33 :=
  SingleCatalog.placed _ c7fee665498fca865 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c57e241d1e2763662) (by decide)

theorem c577fea7b26deda1a : Universal (edge c1ba6389b967802ed) 20 :=
  LeafCertificates.relabel c1ba6389b967802ed c06529d8b9ed37082 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17]).get true (by decide) (by decide) (by exact @cdd902d34f584ae4c) (by decide)

def c4f30a6552446c881 : Rule (edge cf4e75a65743cc82e) :=
  labelled_rule cf4e75a65743cc82e c1ba6389b967802ed c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c577fea7b26deda1a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9b520791f6a6e0ed : Universal (edge cf4e75a65743cc82e) 35 :=
  ScoreSeed.by_scores ([c4f30a6552446c881, cac1890d7c4fb5e95] : List (Rule (edge cf4e75a65743cc82e))).get 35 15 19 (by decide) cd84a24ec21c2f6aa

theorem s73r1t2 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 1 2) 35 :=
  SingleCatalog.placed _ cf4e75a65743cc82e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c9b520791f6a6e0ed) (by decide)

theorem c0b6409a52d9a1556 : Universal (edge c2f71d531b8598075) 22 :=
  LeafCertificates.relabel c2f71d531b8598075 cb836a3b73ef362bd ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17, 18]).get true (by decide) (by decide) (by exact @ceba733248bcb29db) (by decide)

def c4ea8241d23880dc3 : Rule (edge ce70e32c291696c28) :=
  labelled_rule ce70e32c291696c28 c2f71d531b8598075 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c0b6409a52d9a1556) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3366ec044f9e8549 : Rule (edge ce70e32c291696c28) :=
  labelled_rule ce70e32c291696c28 c4dfef25b281e9c46 c9e88790e199f7d0e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    20 13 (by exact @cfe2e30b989809b2b) (by exact @c03119ac3325117dd) (by decide) (by decide)

theorem c2f92f056d4c8fa5e : Universal (edge ce70e32c291696c28) 37 :=
  ScoreSeed.by_scores ([cb0add809bbee9fd1, c4ea8241d23880dc3, c3366ec044f9e8549] : List (Rule (edge ce70e32c291696c28))).get 37 17 20 (by decide) c93c9b3e7f09dfacc

theorem s73r2t2 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 2 2) 37 :=
  SingleCatalog.placed _ ce70e32c291696c28 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c2f92f056d4c8fa5e) (by decide)

theorem c7f0e6588a47aec1c : Universal (edge ce8bea285573c14b6) 20 :=
  LeafCertificates.relabel ce8bea285573c14b6 c9428763be97c3062 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17]).get true (by decide) (by decide) (by exact @c8b3abd59054f1af1) (by decide)

def cc2be2a9538015932 : Rule (edge c7e14c57b16bb6a54) :=
  labelled_rule c7e14c57b16bb6a54 ce8bea285573c14b6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    20 0 (by exact @c7f0e6588a47aec1c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c55b2dd33573a7e32 : Universal (edge c7e14c57b16bb6a54) 35 :=
  ScoreSeed.by_scores ([cc2be2a9538015932, c455d29057e6f1d51] : List (Rule (edge c7e14c57b16bb6a54))).get 35 15 19 (by decide) c96becfd3775eea36

theorem s73r0t3 : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false 0 3) 35 :=
  SingleCatalog.placed _ c7e14c57b16bb6a54 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c55b2dd33573a7e32) (by decide)

theorem s73proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce7f9193f32498573) 8 false r t)
    (29+2*r+2*t+s73cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce7f9193f32498573) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s73cost r t)
  unfold s73cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s73r0t3 R ht
  exact s73tail r t _ (by omega) (by omega) R ht

noncomputable def s73 : SingleCatalog.Site :=
  ⟨"c16-206675212",ce7f9193f32498573,8,false,s73cost,0,s73cap,fun r t => by exact @s73proved r t⟩

theorem c8b91f705b0bfa0ab : Universal (edge cddd13a591d45a4d1) 10 :=
  by_window ([cccb6fea47eb2f44e, c2ca1cd98a5d33949, c3dc37613488c83ee, c2c1ea1cebf846e7a, c69a712798db990c5] : List (Rule (edge cddd13a591d45a4d1))).get 10 5 0 (by decide) (by decide)

def c6f2d56af4254240a : Rule (edge cfbff2dcbfdf521ea) :=
  labelled_rule cfbff2dcbfdf521ea cddd13a591d45a4d1 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    10 0 (by exact @c8b91f705b0bfa0ab) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf377a30b5e27eaad : Universal (edge cfbff2dcbfdf521ea) 12 :=
  by_window ([cdb2b47726670c609, c6f2d56af4254240a, cd18a8029626c1f63, cfb50a19dff014b4b] : List (Rule (edge cfbff2dcbfdf521ea))).get 12 6 0 (by decide) (by decide)

def cdb4018b2639bd818 : Rule (edge c5fdd4ea968c50115) :=
  labelled_rule c5fdd4ea968c50115 cfbff2dcbfdf521ea c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9]).get
    12 0 (by exact @cf377a30b5e27eaad) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c064fa83042050694 : Universal (edge c5fdd4ea968c50115) 14 :=
  by_window ([c22feab368a0fcce4, cdb4018b2639bd818, c364b77e764e216cf, c484df37a617e717a, c7803bdebb9f33d66] : List (Rule (edge c5fdd4ea968c50115))).get 14 7 0 (by decide) (by decide)

def c51ea799558a6de9c : Rule (edge c29226e1292f35839) :=
  labelled_rule c29226e1292f35839 c5fdd4ea968c50115 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 0 (by exact @c064fa83042050694) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc0313966efc9c818 : Universal (edge c29226e1292f35839) 17 :=
  by_window ([c1230fc51ee7dd7db, c51ea799558a6de9c, cb594a0c8dda24986] : List (Rule (edge c29226e1292f35839))).get 17 8 0 (by decide) (by decide)

theorem s80tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s80coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 8 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge cda7861a5bd2799e2))) (p:=8) (edge c29226e1292f35839) {7} 3 ⟨s80labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge c29226e1292f35839) {7} (by exact @cc0313966efc9c818)
    (by omega) (by decide) (fun h => by exact @s80pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c537554c931e4fd43 : Rule (edge c9a8b7a766a9b3d96) :=
  labelled_rule c9a8b7a766a9b3d96 c506505ea77394bb5 c33496ccab69c039a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c4776f07149ac0b33) (by decide) (by decide)

theorem c900f987f24dc3994 : Universal (edge c9a8b7a766a9b3d96) 22 :=
  by_window ([cb7eb8ad1a2d6f9e7, cacea6962d1d840a5, c537554c931e4fd43] : List (Rule (edge c9a8b7a766a9b3d96))).get 22 0 11 (by decide) (by decide)

def c3f8df0877312398b : Rule (edge cda7861a5bd2799e2) :=
  labelled_rule cda7861a5bd2799e2 c506505ea77394bb5 c9a8b7a766a9b3d96 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c900f987f24dc3994) (by decide) (by decide)

theorem c6f667d609e7e9e2f : Universal (edge cda7861a5bd2799e2) 29 :=
  by_window ([c249448649ec5a518, c3f8df0877312398b, cb45d3b50883382bf] : List (Rule (edge cda7861a5bd2799e2))).get 29 0 13 (by decide) (by decide)

theorem s80r0t0 : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 8 false 0 0) 29 :=
  SingleCatalog.placed _ cda7861a5bd2799e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c6f667d609e7e9e2f) (by decide)

theorem c2dc23985a365d64e : Universal (edge cfebf37ab99f04dec) 17 :=
  LeafCertificates.relabel cfebf37ab99f04dec c29226e1292f35839 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @cc0313966efc9c818) (by decide)

def c911646bf30d7d6a1 : Rule (edge c23ada2033e4a329b) :=
  labelled_rule c23ada2033e4a329b cfebf37ab99f04dec c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3)]).get
    17 4 (by exact @c2dc23985a365d64e) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem cabf46b3ac36e33b3 : Universal (edge c23ada2033e4a329b) 31 :=
  by_window ([cba9ed531d3e4475e, c911646bf30d7d6a1] : List (Rule (edge c23ada2033e4a329b))).get 31 6 4 (by decide) (by decide)

theorem s80r1t0 : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 8 false 1 0) 31 :=
  SingleCatalog.placed _ c23ada2033e4a329b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cabf46b3ac36e33b3) (by decide)

theorem s80proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 8 false r t)
    (29+2*r+2*t+s80cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cda7861a5bd2799e2) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s80cost r t)
  unfold s80cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s80r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s80r1t0 R ht
  exact s80tail r t _ (by omega) (by omega) R ht

noncomputable def s80 : SingleCatalog.Site :=
  ⟨"c16-224298410",cda7861a5bd2799e2,8,false,s80cost,0,s80cap,fun r t => by exact @s80proved r t⟩

theorem c9a0e7b5e9892cc6d : Universal (edge c356deafa7540365f) 26 :=
  by_window ([ce3083de9b3bff831, ce8b44a1b60b1e706] : List (Rule (edge c356deafa7540365f))).get 26 0 11 (by decide) (by decide)

def ccd936fc555996a24 : Rule (edge c3775dfb929ab4b64) :=
  labelled_rule c3775dfb929ab4b64 cff40d2ed260918f0 cad8669f5327e49fd ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    7 12 (by exact @cab3845b0147c9242) (by exact @c171bebf9265721ad) (by decide) (by decide)

theorem cf2a81951235091fb : Universal (edge c3775dfb929ab4b64) 28 :=
  by_window ([cfa48317155354ffe, ccd936fc555996a24] : List (Rule (edge c3775dfb929ab4b64))).get 28 0 12 (by decide) (by decide)

theorem cdcf87e5aed225bd5 : Universal (edge cfc0dc2b48456cc91) 30 :=
  by_window ([cfd77fe6c19b77400, ca8cf989953536929] : List (Rule (edge cfc0dc2b48456cc91))).get 30 0 13 (by decide) (by decide)

theorem ce7eaeaae74717cd6 : Universal (edge c416120aba62e2f0e) 32 :=
  by_window ([c5d597ed3307b7896, c123affd14169866e] : List (Rule (edge c416120aba62e2f0e))).get 32 0 13 (by decide) (by decide)

theorem s81pruned (j e : ℕ) (small : 12+j<17) (enough : s81coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce94c0bf139a3cb10) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cccb1c57bfd77566b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c708a20397f63b6ec) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c356deafa7540365f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9a0e7b5e9892cc6d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3775dfb929ab4b64 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cf2a81951235091fb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfc0dc2b48456cc91 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdcf87e5aed225bd5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c416120aba62e2f0e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ce7eaeaae74717cd6) (by omega)

theorem s81tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s81coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cda7861a5bd2799e2)) (p:=12) (edge ce94c0bf139a3cb10) {7} 3 ⟨s81labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge ce94c0bf139a3cb10) {7} (by exact @c15d6d40a01ed2725)
    (by omega) (by decide) (fun h => by exact @s81pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s81r0t0 : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cda7861a5bd2799e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c6f667d609e7e9e2f) (by decide)

def c287af386e13b12ad : Rule (edge c461c8d1a075b413e) :=
  labelled_rule c461c8d1a075b413e c333a878e83ea8d96 c82dd4dcc9d06f056 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c8daf71294e8333c5) (by decide) (by decide)

theorem c97402a5cdda23936 : Universal (edge c461c8d1a075b413e) 31 :=
  by_window ([c287af386e13b12ad, ccbc4a902016c1814] : List (Rule (edge c461c8d1a075b413e))).get 31 3 13 (by decide) (by decide)

theorem s81r1t0 : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c461c8d1a075b413e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c97402a5cdda23936) (by decide)

theorem s81proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cda7861a5bd2799e2) 12 true r t)
    (29+2*r+2*t+s81cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cda7861a5bd2799e2) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s81cost r t)
  unfold s81cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s81r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s81r1t0 R ht
  exact s81tail r t _ (by omega) (by omega) R ht

noncomputable def s81 : SingleCatalog.Site :=
  ⟨"c16-224298410",cda7861a5bd2799e2,12,true,s81cost,0,s81cap,fun r t => by exact @s81proved r t⟩

theorem s90pruned (j e : ℕ) (small : 12+j<20) (enough : s90coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cd9bdb2d9f8d6c7ab) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c17de6738a325accf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc280edc5b7e76b65) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c03fb51eef055ce64 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cf069cc2fcfeca19c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9b9579bdad570d81 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c03244884e46234e6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1decba2427675a61 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb8a4b4493769b34f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc506c70eafd4b402 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5a7fe2b9d25108c1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c303146e2a0722f99 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c9adb9a1243baadc1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c497bfca60ff3b8f4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cc6233f1f039b05b6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6ffbb24cca71632e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c6896d579ab9df0f2) (by omega)

theorem s90tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s90coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c45ed9493ae589c13)) (p:=5) (edge cd9bdb2d9f8d6c7ab) {0} 3 ⟨s90labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cd9bdb2d9f8d6c7ab) {0} (by exact @c2ca9ac2bdb166711)
    (by omega) (by decide) (fun h => by exact @s90pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s90proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true r t)
    (29+2*r+2*t+s90cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c45ed9493ae589c13) 5 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s90cost r t)
  unfold s90cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s90r0t2 R ht
  exact s90tail r t _ (by omega) (by omega) R ht

noncomputable def s90 : SingleCatalog.Site :=
  ⟨"c16-226807540",c45ed9493ae589c13,5,true,s90cost,0,s90cap,fun r t => by exact @s90proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

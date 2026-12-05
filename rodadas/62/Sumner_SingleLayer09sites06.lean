import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x03
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c779be8ffa2a513d1 : Universal (edge ce1ed05ce6ebcc12f) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce1ed05ce6ebcc12f))).get ([c1fc36e3ab93ae2d5] : List (PortOrder.Rule (edge ce1ed05ce6ebcc12f))).get 38 19 (by decide) (by decide) (by decide)

theorem s41pruned (j e : ℕ) (small : 12+j<20) (enough : s41coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c5187f5b9d7047be1) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb6c7954d948bd3b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c57aa3d5fb043c5b3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1cda2ab191cfedb3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4886e18473e05a67) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a5685d5e5e0d5ae (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c25872b4a24cb00b0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd0a871443c01d51c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb33e4a760376b424) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca38744c524575037 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c2df5c74594f8b98f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf619a375d7993063 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2864cabf57f4d6b7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf1b537eefe2bea0e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c1a0eaf6bbdf26875) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce1ed05ce6ebcc12f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c779be8ffa2a513d1) (by omega)

theorem s41tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s41coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cc7a04426b8712f82)) (p:=3) (edge c5187f5b9d7047be1) {2} 3 ⟨s41labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c5187f5b9d7047be1) {2} (by exact @c40863771c1a5c307)
    (by omega) (by decide) (fun h => by exact @s41pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s41r1t0 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 1 0) 31 :=
  SingleCatalog.placed _ cec989a2ba74f3943 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c99afbf60e0b4ed49) (by decide)

theorem s41r4t0 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 4 0) 37 :=
  SingleCatalog.placed _ c74c62e82eba5cd8f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca588a6c9f9881147) (by decide)

theorem s41r0t1 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c042b56194fa76b97 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd5ac0a8b6f1c733d) (by decide)

theorem s41r1t1 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 1 1) 33 :=
  SingleCatalog.placed _ cb49cd43966169922 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c454010b7ae395af9) (by decide)

theorem s41r2t1 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 2 1) 35 :=
  SingleCatalog.placed _ c47f1965202715c84 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c3040596525e155c1) (by decide)

theorem s41r0t2 : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true 0 2) 33 :=
  SingleCatalog.placed _ c298dd55036145811 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c711f3b5b489dc117) (by decide)

theorem s41proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true r t)
    (29+2*r+2*t+s41cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cc7a04426b8712f82) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s41cost r t)
  unfold s41cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s41r0t2 R ht
  exact s41tail r t _ (by omega) (by omega) R ht

noncomputable def s41 : SingleCatalog.Site :=
  ⟨"c16-118500083",cc7a04426b8712f82,3,true,s41cost,0,s41cap,fun r t => by exact @s41proved r t⟩

def c0c961906fcd5fb41 : Rule (edge c8c4ce77b6181fa13) :=
  labelled_rule c8c4ce77b6181fa13 c506505ea77394bb5 c4afd27dd46e6aa5f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c44c383f133e95e18) (by decide) (by decide)

theorem ce3a79ecc0877d683 : Universal (edge c8c4ce77b6181fa13) 28 :=
  ScoreSeed.by_scores ([cd28b55004ef080bb, c0c961906fcd5fb41] : List (Rule (edge c8c4ce77b6181fa13))).get 28 12 17 (by decide) c57bc60dcb04b64a4

def c6f9e5596ea16ae87 : Rule (edge c812a9586857f1bb6) :=
  labelled_rule c812a9586857f1bb6 c506505ea77394bb5 c1b398795d1fbe0e8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c7cd9501fb08eb601) (by decide) (by decide)

theorem ce85ddc6314f133f6 : Universal (edge c812a9586857f1bb6) 30 :=
  ScoreSeed.by_scores ([cb8c60b0bf7d2fcb5, c6f9e5596ea16ae87] : List (Rule (edge c812a9586857f1bb6))).get 30 13 17 (by decide) cc6a5494b02119a9e

def ccf4bbeea2857e50f : Rule (edge ce623f660072486ad) :=
  labelled_rule ce623f660072486ad c506505ea77394bb5 c1a7b7a9257b0c19d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c133b11ea97fda0f2) (by decide) (by decide)

theorem cf4e23caa3c9c2a98 : Universal (edge ce623f660072486ad) 32 :=
  ScoreSeed.by_scores ([ce44e0982f9b14b5e, ccf4bbeea2857e50f] : List (Rule (edge ce623f660072486ad))).get 32 14 19 (by decide) c483421bc656956f1

def c5bb3a81f8e825f95 : Rule (edge cd193b40a89c6a0da) :=
  labelled_rule cd193b40a89c6a0da c506505ea77394bb5 c234cc1e679fefaf8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8aa743dde267b789) (by decide) (by decide)

theorem c07e28fc9719180fe : Universal (edge cd193b40a89c6a0da) 34 :=
  ScoreSeed.by_scores ([ca8b8ac5892de569e, c5bb3a81f8e825f95] : List (Rule (edge cd193b40a89c6a0da))).get 34 15 21 (by decide) cb2baa30d28e76f99

def c83a24b7edfb94207 : Rule (edge c17c88a9c137a6553) :=
  labelled_rule c17c88a9c137a6553 c506505ea77394bb5 c4a0b533c73503bb9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7abf99afd279774b) (by decide) (by decide)

theorem ce2d5c1e304750cb6 : Universal (edge c17c88a9c137a6553) 36 :=
  ScoreSeed.by_scores ([c93ca29e8ea8c9e36, c83a24b7edfb94207] : List (Rule (edge c17c88a9c137a6553))).get 36 16 21 (by decide) c2e4ac1f2e95365a9

def cab7fff9c7eb37085 : Rule (edge cf917b28cc48a2443) :=
  labelled_rule cf917b28cc48a2443 c506505ea77394bb5 c76ffbef8474ac0d4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1cef8069c005eab0) (by decide) (by decide)

theorem cb28e871584424fb2 : Universal (edge cf917b28cc48a2443) 38 :=
  ScoreSeed.by_scores ([cd3e4c31cbe5e8172, cab7fff9c7eb37085] : List (Rule (edge cf917b28cc48a2443))).get 38 17 21 (by decide) cf0d6c9e37415b1df

def c4e3b6d6f8a9d4629 : Rule (edge cd37382d27f7bec09) :=
  labelled_rule cd37382d27f7bec09 c506505ea77394bb5 c569fe88afa5c720c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c77481f91299f0cfc) (by decide) (by decide)

theorem cae9565af48858e86 : Universal (edge cd37382d27f7bec09) 40 :=
  ScoreSeed.by_scores ([c4e3b6d6f8a9d4629, cdeeba2a41abac8e3] : List (Rule (edge cd37382d27f7bec09))).get 40 18 21 (by decide) c5650a4f83574d6b9

noncomputable def cc41f1d65563e92c2 : PortOrder.Rule (edge c33ccfa101b55d36e) :=
  PortOrder.labelled c33ccfa101b55d36e (PortOrder.four 0 9 11 0) (PortOrder.four 0 9 20 0) (PortOrder.four 0 20 20 0)
    (PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c7fc17bbaef25a4d4 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c24ffee5d32aab04e c7fc17bbaef25a4d4 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c60bb4394bdb7f8aa) (by exact @c69f1432a9e008eb5) (by exact @c7227043c9b76d235))
    c919f5ae8ce88bd8b (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c33ccfa101b55d36e.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c24ffee5d32aab04e c7fc17bbaef25a4d4 c506505ea77394bb5) p)) (c919f5ae8ce88bd8b e.1) (c919f5ae8ce88bd8b e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c9cf1b912a4bbaa2a : Universal (edge c33ccfa101b55d36e) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c33ccfa101b55d36e))).get ([cc41f1d65563e92c2] : List (PortOrder.Rule (edge c33ccfa101b55d36e))).get 42 21 (by decide) (by decide) (by decide)

theorem s74pruned (j e : ℕ) (small : 12+j<22) (enough : s74coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c026b57e00e06e10d) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8475a4f67433bb9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cb532063e93d16ff6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5d5a3a2de5c4e5a8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ca43c206c1f4bcb0f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8c4ce77b6181fa13 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce3a79ecc0877d683) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c812a9586857f1bb6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ce85ddc6314f133f6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce623f660072486ad (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cf4e23caa3c9c2a98) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd193b40a89c6a0da (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c07e28fc9719180fe) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c17c88a9c137a6553 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ce2d5c1e304750cb6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf917b28cc48a2443 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb28e871584424fb2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd37382d27f7bec09 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cae9565af48858e86) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c33ccfa101b55d36e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c9cf1b912a4bbaa2a) (by omega)

theorem s74tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s74coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cc6933bec8b3b22f9)) (p:=12) (edge c026b57e00e06e10d) {11} 3 ⟨s74labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c026b57e00e06e10d) {11} (by exact @ca5c3c0db29aef0e7)
    (by omega) (by decide) (fun h => by exact @s74pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c35703241ce7b6ae8 : Rule (edge cc6933bec8b3b22f9) :=
  labelled_rule cc6933bec8b3b22f9 c506505ea77394bb5 c15fb30c6b13149f7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c475520d881f37b2f) (by decide) (by decide)

theorem cb30345e0144ace82 : Universal (edge cc6933bec8b3b22f9) 29 :=
  ScoreSeed.by_scores ([c9cf91ff0d62a9492, c35703241ce7b6ae8] : List (Rule (edge cc6933bec8b3b22f9))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge cc6933bec8b3b22f9) (E:=edge c29929a76097359a4) (by decide) c9084def7934fd21c (by decide))

theorem s74r0t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cc6933bec8b3b22f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb30345e0144ace82) (by decide)

def c3e7f5e4383d28118 : Rule (edge cf12e04a31e79f9b1) :=
  labelled_rule cf12e04a31e79f9b1 c506505ea77394bb5 cd19c1ad564c79dc9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cf370b407a3c21c9d) (by decide) (by decide)

theorem c4733ed835761304e : Universal (edge cf12e04a31e79f9b1) 31 :=
  ScoreSeed.by_scores ([c4003a58f4ae7c84b, c3e7f5e4383d28118] : List (Rule (edge cf12e04a31e79f9b1))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge cf12e04a31e79f9b1) (E:=edge c56ff472118710a7d) (by decide) c2db57213a049fb31 (by decide))

theorem s74r1t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cf12e04a31e79f9b1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c4733ed835761304e) (by decide)

def c57fc558a6055fe02 : Rule (edge cc6f67b9f7358a879) :=
  labelled_rule cc6f67b9f7358a879 c506505ea77394bb5 cf8fee6e4f3304d8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c6e90b31f71c9ce1b) (by decide) (by decide)

theorem ca2e007f3993ba5d9 : Universal (edge cc6f67b9f7358a879) 33 :=
  ScoreSeed.by_scores ([c120706645d323236, c57fc558a6055fe02] : List (Rule (edge cc6f67b9f7358a879))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge cc6f67b9f7358a879) (E:=edge caacb4913a638ba6c) (by decide) c95a5b49e646400c2 (by decide))

theorem s74r2t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cc6f67b9f7358a879 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ca2e007f3993ba5d9) (by decide)

def c24e733272627af42 : Rule (edge cba2a8057d49c44b2) :=
  labelled_rule cba2a8057d49c44b2 c506505ea77394bb5 c6aada2f4b62327e2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c422827c3f81de341) (by decide) (by decide)

theorem cf30976e31150b66e : Universal (edge cba2a8057d49c44b2) 35 :=
  ScoreSeed.by_scores ([c61c6c5f3594fc40e, c24e733272627af42] : List (Rule (edge cba2a8057d49c44b2))).get 35 15 20 (by decide) (PortOrder.turn_middle (D:=edge cba2a8057d49c44b2) (E:=edge c5e1b92c0e5a8b2b8) (by decide) c1950145e69627957 (by decide))

theorem s74r3t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cba2a8057d49c44b2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cf30976e31150b66e) (by decide)

def c4a9276ad3c1257f6 : Rule (edge cc5a1223a49de22fe) :=
  labelled_rule cc5a1223a49de22fe c469667da853d8c7c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c710896841c7b54c5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9d334fba32f405c7 : Rule (edge cc5a1223a49de22fe) :=
  labelled_rule cc5a1223a49de22fe c506505ea77394bb5 c86812624c0d35973 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c8d7b6439aa2e87f8) (by decide) (by decide)

theorem c001b0cbfe7c3c518 : Universal (edge cc5a1223a49de22fe) 37 :=
  ScoreSeed.by_scores ([c4a9276ad3c1257f6, c9d334fba32f405c7, cd37ee22b21063206] : List (Rule (edge cc5a1223a49de22fe))).get 37 16 21 (by decide) (PortOrder.turn_middle (D:=edge cc5a1223a49de22fe) (E:=edge cda3cc3b1dea301b5) (by decide) cddb0cd22a6dac61e (by decide))

theorem s74r4t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cc5a1223a49de22fe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c001b0cbfe7c3c518) (by decide)

def c2fa05b6a82a25e3a : Rule (edge c24b887b603b5ff42) :=
  labelled_rule c24b887b603b5ff42 c627a3fdb6c89698e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c596cb34613368d3e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0e435349c588fad3 : Rule (edge c24b887b603b5ff42) :=
  labelled_rule c24b887b603b5ff42 c506505ea77394bb5 cc2649f74c2364b03 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cc836cad843e5e8a5) (by decide) (by decide)

theorem c15c0c037834e2eaf : Universal (edge c24b887b603b5ff42) 39 :=
  ScoreSeed.by_scores ([c2fa05b6a82a25e3a, c0e435349c588fad3, cbc25c6fe6a7c6f78] : List (Rule (edge c24b887b603b5ff42))).get 39 17 21 (by decide) (PortOrder.turn_middle (D:=edge c24b887b603b5ff42) (E:=edge ca59ff7457b7a3b82) (by decide) c04d0495090401279 (by decide))

theorem s74r5t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c24b887b603b5ff42 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c15c0c037834e2eaf) (by decide)

theorem c1c6d3172ac3bab7d : Universal (edge c8d2cb2aadfaa6156) 23 :=
  combine_pieces c8d2cb2aadfaa6156 c853f10b8127efa22 c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 11 (by exact @cd5499aeca367c922) (by exact @c692e1110c6817e6b) (by decide) (by decide)

def cd61c15102ebc5756 : Rule (edge c00b43830dfb82147) :=
  labelled_rule c00b43830dfb82147 c8d2cb2aadfaa6156 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    23 0 (by exact @c1c6d3172ac3bab7d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c523c27e31a058711 : Rule (edge c00b43830dfb82147) :=
  labelled_rule c00b43830dfb82147 c506505ea77394bb5 c2feab9bcf5ce43b7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @c18ba2760930fc267) (by decide) (by decide)

theorem c96489fdd2af51937 : Universal (edge c00b43830dfb82147) 41 :=
  ScoreSeed.by_scores ([cd61c15102ebc5756, c523c27e31a058711, c99989f7f66099c68] : List (Rule (edge c00b43830dfb82147))).get 41 18 21 (by decide) (PortOrder.turn_middle (D:=edge c00b43830dfb82147) (E:=edge c70ea6240f1575dec) (by decide) c56efa600bd0ce244 (by decide))

theorem s74r6t0 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c00b43830dfb82147 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c96489fdd2af51937) (by decide)

def cc802168a66082f6d : Rule (edge ca0ed7f27983fbc56) :=
  labelled_rule ca0ed7f27983fbc56 c506505ea77394bb5 cc4f8a2abb3d2663a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c1893b2d4b3be0f6e) (by decide) (by decide)

theorem c81f10fccd2647565 : Universal (edge ca0ed7f27983fbc56) 31 :=
  ScoreSeed.by_scores ([c00aaebc1d9f596ce, cc802168a66082f6d] : List (Rule (edge ca0ed7f27983fbc56))).get 31 13 18 (by decide) c42d392e049fae9a7

theorem s74r0t1 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 0 1) 31 :=
  SingleCatalog.placed _ ca0ed7f27983fbc56 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c81f10fccd2647565) (by decide)

def cba7aff31d9f0200b : Rule (edge c4efd970d8b3dffd8) :=
  labelled_rule c4efd970d8b3dffd8 c506505ea77394bb5 c1f4aafff78e7263d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c9bbc96edbebb3b03) (by decide) (by decide)

theorem c242983dbdd636197 : Universal (edge c4efd970d8b3dffd8) 33 :=
  ScoreSeed.by_scores ([c35f4939d0616f18b, cba7aff31d9f0200b] : List (Rule (edge c4efd970d8b3dffd8))).get 33 14 19 (by decide) c9fa4b40b2780b79d

theorem s74r1t1 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c4efd970d8b3dffd8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c242983dbdd636197) (by decide)

def c7f2facb930990c68 : Rule (edge c637d0776f13f120e) :=
  labelled_rule c637d0776f13f120e c506505ea77394bb5 c6a6bf7f2463f7b30 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ca980f534773d5b33) (by decide) (by decide)

theorem c8898aa2f2fcfa7d9 : Universal (edge c637d0776f13f120e) 35 :=
  ScoreSeed.by_scores ([cd2fbcfb0baf0ce09, c7f2facb930990c68] : List (Rule (edge c637d0776f13f120e))).get 35 15 19 (by decide) c65e66c7f60b991b8

theorem s74r2t1 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c637d0776f13f120e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c8898aa2f2fcfa7d9) (by decide)

def c3d8de6f6bff521c1 : Rule (edge c186516f17d939b5e) :=
  labelled_rule c186516f17d939b5e c506505ea77394bb5 ca60c659e9849914a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c59f46ca758f85165) (by decide) (by decide)

def cc86017183bf4fe92 : Rule (edge c186516f17d939b5e) :=
  labelled_rule c186516f17d939b5e c610b7f39ce6e06a1 c2d63f2bdc0fb6c91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c5022d89c3c8ba27a) (by decide) (by decide)

theorem c42cd442038aa8c93 : Universal (edge c186516f17d939b5e) 37 :=
  ScoreSeed.by_scores ([c4fdc608494402e73, c3d8de6f6bff521c1, cc86017183bf4fe92] : List (Rule (edge c186516f17d939b5e))).get 37 16 21 (by decide) c902b21978aee1559

theorem s74r3t1 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c186516f17d939b5e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c42cd442038aa8c93) (by decide)

theorem c764e14f0d720a7a2 : Universal (edge ca94f7514c0dffee6) 22 :=
  combine_pieces ca94f7514c0dffee6 cf9afa69724ed1c1d c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @cb1c0e6cb683f6ef8) (by exact @c692e1110c6817e6b) (by decide) (by decide)

def c7a2c4d68200588d7 : Rule (edge c790010c3508ee372) :=
  labelled_rule c790010c3508ee372 ca94f7514c0dffee6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c764e14f0d720a7a2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cacf2b6e6faca42b3 : Rule (edge c790010c3508ee372) :=
  labelled_rule c790010c3508ee372 c506505ea77394bb5 c6b22dfd4a4b9e1c8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c71513eb713d8f499) (by decide) (by decide)

def c544710a5790e603d : Rule (edge c790010c3508ee372) :=
  labelled_rule c790010c3508ee372 c8fc51f7eb37c7936 c2d63f2bdc0fb6c91 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c5022d89c3c8ba27a) (by decide) (by decide)

theorem c8109dcfe2bd1c5af : Universal (edge c790010c3508ee372) 39 :=
  ScoreSeed.by_scores ([c7a2c4d68200588d7, cacf2b6e6faca42b3, c544710a5790e603d] : List (Rule (edge c790010c3508ee372))).get 39 17 21 (by decide) c65db1aa469c9d79b

theorem s74r4t1 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c790010c3508ee372 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8109dcfe2bd1c5af) (by decide)

theorem ceee683d2fe522e19 : Universal (edge c84752ddece72ca58) 20 :=
  combine_pieces c84752ddece72ca58 c0e9467b64dcf1c28 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c8c75a1ed4031cf53) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c7dfdf8ee88929069 : Rule (edge c147907950a1a609b) :=
  labelled_rule c147907950a1a609b c506505ea77394bb5 c84752ddece72ca58 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ceee683d2fe522e19) (by decide) (by decide)

theorem cf25480a95084ecfb : Universal (edge c147907950a1a609b) 33 :=
  ScoreSeed.by_scores ([c477567d69e9cdba6, c7dfdf8ee88929069] : List (Rule (edge c147907950a1a609b))).get 33 14 19 (by decide) cfefa334caf9e5a6b

theorem s74r0t2 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c147907950a1a609b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf25480a95084ecfb) (by decide)

theorem cbfa3fc41fc23b742 : Universal (edge c751d3a79c6bb2a7e) 20 :=
  LeafCertificates.relabel c751d3a79c6bb2a7e c88231e3916e0bffc ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6, 11, 12, 13]).get false (by decide) (by decide) (by exact @c33c80387d789a1df) (by decide)

theorem c31bc222f602c74a2 : Universal (edge c59ad2cfb0e2328ef) 20 :=
  combine_pieces c59ad2cfb0e2328ef c751d3a79c6bb2a7e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cbfa3fc41fc23b742) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cc524bd8bc852fab1 : Rule (edge c2587c88af4e9753a) :=
  labelled_rule c2587c88af4e9753a c506505ea77394bb5 c59ad2cfb0e2328ef ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c31bc222f602c74a2) (by decide) (by decide)

theorem c473684a990b42b41 : Universal (edge c2587c88af4e9753a) 35 :=
  ScoreSeed.by_scores ([caac47596d5fd561b, cc524bd8bc852fab1] : List (Rule (edge c2587c88af4e9753a))).get 35 15 19 (by decide) c253cdbf67add8f82

theorem s74r1t2 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c2587c88af4e9753a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c473684a990b42b41) (by decide)

def c757b05a87c7b3b82 : Rule (edge c6ec70ed72680cd6e) :=
  labelled_rule c6ec70ed72680cd6e c506505ea77394bb5 cf42aa53c70e9d289 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c4759531aa03151a6) (by decide) (by decide)

def c76cb903a5ef171e5 : Rule (edge c6ec70ed72680cd6e) :=
  labelled_rule c6ec70ed72680cd6e c23c160a343dda29e cd7a25087e3206c45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13), .inl 3, .inl 4]).get
    5 22 (by exact @c3eac7d81e22cfc6b) (by exact @cc024f6fe9254fd19) (by decide) (by decide)

theorem c2b83278cd071648c : Universal (edge c6ec70ed72680cd6e) 37 :=
  ScoreSeed.by_scores ([cde4d5de311692c97, c757b05a87c7b3b82, c76cb903a5ef171e5] : List (Rule (edge c6ec70ed72680cd6e))).get 37 16 21 (by decide) c4a882ed303182b29

theorem s74r2t2 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c6ec70ed72680cd6e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c2b83278cd071648c) (by decide)

theorem c8f4281195889de9e : Universal (edge c69a6b6182592050f) 20 :=
  combine_pieces c69a6b6182592050f c759065322d3fd421 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cf70659eac22eb77c) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c0bf2504646737101 : Rule (edge cf2f3fc51ab19eb4c) :=
  labelled_rule cf2f3fc51ab19eb4c c506505ea77394bb5 c69a6b6182592050f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8f4281195889de9e) (by decide) (by decide)

theorem c85e5fc91541c6e87 : Universal (edge cf2f3fc51ab19eb4c) 35 :=
  ScoreSeed.by_scores ([cad19b4b74ce488d4, c0bf2504646737101] : List (Rule (edge cf2f3fc51ab19eb4c))).get 35 15 19 (by decide) ca3b7429a86c8c176

theorem s74r0t3 : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true 0 3) 35 :=
  SingleCatalog.placed _ cf2f3fc51ab19eb4c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c85e5fc91541c6e87) (by decide)

theorem s74proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true r t)
    (29+2*r+2*t+s74cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cc6933bec8b3b22f9) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s74cost r t)
  unfold s74cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s74r0t3 R ht
  exact s74tail r t _ (by omega) (by omega) R ht

noncomputable def s74 : SingleCatalog.Site :=
  ⟨"c16-214539662",cc6933bec8b3b22f9,12,true,s74cost,0,s74cap,fun r t => by exact @s74proved r t⟩

theorem cb2ab75b6fbddbab2 : Universal (edge c0921c507f10114e7) 14 :=
  combine_pieces c0921c507f10114e7 ca02c9fdc6110fd6f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 3 (by exact @cfedfb27e1a725340) (by exact @c23283b870e88006f) (by decide) (by decide)

def c654555a46585ca10 : Rule (edge cb3decc741460f970) :=
  labelled_rule cb3decc741460f970 c506505ea77394bb5 c0921c507f10114e7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cb2ab75b6fbddbab2) (by decide) (by decide)

theorem cef688007decc2af1 : Universal (edge cb3decc741460f970) 24 :=
  by_window ([c654555a46585ca10, c087f3b786bc60505] : List (Rule (edge cb3decc741460f970))).get 24 0 11 (by decide) (by decide)

theorem c78e99e7e9318f9eb : Universal (edge c058ef1a4429c2592) 16 :=
  combine_pieces c058ef1a4429c2592 c0d1c8fdaaaf87102 c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3]).get
    15 6 (by exact @c9f613cd9203b165b) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c5c74ee769d46cd12 : Rule (edge c5f15459eb5f0effa) :=
  labelled_rule c5f15459eb5f0effa c506505ea77394bb5 c058ef1a4429c2592 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c78e99e7e9318f9eb) (by decide) (by decide)

theorem c07b6fdc084068b8e : Universal (edge c5f15459eb5f0effa) 28 :=
  ScoreSeed.by_scores ([c384c1ed9e43e8f1f, c5c74ee769d46cd12] : List (Rule (edge c5f15459eb5f0effa))).get 28 13 15 (by decide) c3f2314a957765d9d

theorem cff3bb47074c84969 : Universal (edge c058968acd911ec04) 17 :=
  combine_pieces c058968acd911ec04 cc4eb69fa1f06eb2a c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    17 3 (by exact @cce02a1b69bad27e9) (by exact @c23283b870e88006f) (by decide) (by decide)

def c012d68713a078120 : Rule (edge ce8762efb7f8aa55b) :=
  labelled_rule ce8762efb7f8aa55b c506505ea77394bb5 c058968acd911ec04 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cff3bb47074c84969) (by decide) (by decide)

theorem ca53ac3872b746ab5 : Universal (edge ce8762efb7f8aa55b) 30 :=
  ScoreSeed.by_scores ([c26b9a7ccd45a2fb6, c012d68713a078120] : List (Rule (edge ce8762efb7f8aa55b))).get 30 14 16 (by decide) c126f15a9b9e40da7

theorem c8735c7f0eb3fd3b8 : Universal (edge c4b1f75ba834dc8e8) 17 :=
  combine_pieces c4b1f75ba834dc8e8 cc4eb69fa1f06eb2a c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    17 4 (by exact @cce02a1b69bad27e9) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c16532af7e8d5f478 : Rule (edge cc394801011682482) :=
  labelled_rule cc394801011682482 c506505ea77394bb5 c4b1f75ba834dc8e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c8735c7f0eb3fd3b8) (by decide) (by decide)

theorem c8369ceb83077dbe3 : Universal (edge cc394801011682482) 32 :=
  ScoreSeed.by_scores ([c16532af7e8d5f478, c792c5a3402b59002] : List (Rule (edge cc394801011682482))).get 32 15 16 (by decide) c2f0db6b49c526234

theorem s76pruned (j e : ℕ) (small : 12+j<17) (enough : s76coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cc4eb69fa1f06eb2a) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb3decc741460f970 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cef688007decc2af1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8bd991a99dbfc4cc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c0ef251e41c85919d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5f15459eb5f0effa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c07b6fdc084068b8e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce8762efb7f8aa55b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ca53ac3872b746ab5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc394801011682482 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c8369ceb83077dbe3) (by omega)

theorem s76tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s76coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c8bd97ce71bbd70ab) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c8bd97ce71bbd70ab)) (p:=12) (edge cc4eb69fa1f06eb2a) {11} 3 ⟨s76labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge cc4eb69fa1f06eb2a) {11} (by exact @cce02a1b69bad27e9)
    (by omega) (by decide) (fun h => by exact @s76pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c215f523915b86ba5 : Universal (edge c755a9bd1cd36be18) 17 :=
  combine_pieces c755a9bd1cd36be18 c0d1c8fdaaaf87102 c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 7 (by exact @c9f613cd9203b165b) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

def c6b6a246ce77014b7 : Rule (edge c8bd97ce71bbd70ab) :=
  labelled_rule c8bd97ce71bbd70ab c506505ea77394bb5 c755a9bd1cd36be18 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c215f523915b86ba5) (by decide) (by decide)

theorem c1a8e2767b9fa0c02 : Universal (edge c8bd97ce71bbd70ab) 29 :=
  ScoreSeed.by_scores ([c2432958cb37fc3dd, c6b6a246ce77014b7, c7c9ddaa8f7f6c3c1] : List (Rule (edge c8bd97ce71bbd70ab))).get 29 13 15 (by decide) (PortOrder.turn_middle (D:=edge c8bd97ce71bbd70ab) (E:=edge c409b6c1ca17c1607) (by decide) c6428bd6afef438e5 (by decide))

theorem s76r0t0 : Universal (PendantPivot.Growth (edge c8bd97ce71bbd70ab) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c8bd97ce71bbd70ab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c1a8e2767b9fa0c02) (by decide)

theorem c4d2677897b5534b0 : Universal (edge c9494b2a35784dda8) 19 :=
  combine_pieces c9494b2a35784dda8 c0d1c8fdaaaf87102 c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    15 9 (by exact @c9f613cd9203b165b) (by exact @c76806c73759d4979) (by decide) (by decide)

def c2a48611b4dd4f568 : Rule (edge c25e9ddd529900cdd) :=
  labelled_rule c25e9ddd529900cdd c506505ea77394bb5 c9494b2a35784dda8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c4d2677897b5534b0) (by decide) (by decide)

theorem c406995c0a997fe52 : Universal (edge c25e9ddd529900cdd) 31 :=
  ScoreSeed.by_scores ([c81e61b854814f38e, c2a48611b4dd4f568, ca37a33b1a1be0b00] : List (Rule (edge c25e9ddd529900cdd))).get 31 14 15 (by decide) c10cba8d0cccbcaec

theorem s76r1t0 : Universal (PendantPivot.Growth (edge c8bd97ce71bbd70ab) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c25e9ddd529900cdd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c406995c0a997fe52) (by decide)

theorem s76proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c8bd97ce71bbd70ab) 12 true r t)
    (29+2*r+2*t+s76cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c8bd97ce71bbd70ab) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s76cost r t)
  unfold s76cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s76r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s76r1t0 R ht
  exact s76tail r t _ (by omega) (by omega) R ht

noncomputable def s76 : SingleCatalog.Site :=
  ⟨"c16-214539697",c8bd97ce71bbd70ab,12,true,s76cost,0,s76cap,fun r t => by exact @s76proved r t⟩

noncomputable def c32842deafc1ab875 : PortOrder.Rule (edge cb35a75c0f20b3998) :=
  PortOrder.labelled cb35a75c0f20b3998 (PortOrder.four 0 3 13 0) (PortOrder.four 0 3 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf2b287a211afe2d9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cf2b287a211afe2d9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c323bee0d18e0488c) (by exact @c7227043c9b76d235))
    c0e879e7fdd9ed3f8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cb35a75c0f20b3998.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cf2b287a211afe2d9 c506505ea77394bb5) p)) (c0e879e7fdd9ed3f8 e.1) (c0e879e7fdd9ed3f8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c6c76d5ce4fc67de1 : Universal (edge cb35a75c0f20b3998) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb35a75c0f20b3998))).get ([c32842deafc1ab875] : List (PortOrder.Rule (edge cb35a75c0f20b3998))).get 34 17 (by decide) (by decide) (by decide)

theorem c3a3dd297d25098e2 : Universal (edge cefe0bedc074e3cc4) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cefe0bedc074e3cc4))).get ([cab5ad03b9f756674] : List (PortOrder.Rule (edge cefe0bedc074e3cc4))).get 38 19 (by decide) (by decide) (by decide)

def c205c1c2a4088dd73 : Rule (edge c8fca3a800dbf7f26) :=
  labelled_rule c8fca3a800dbf7f26 c506505ea77394bb5 c3191a74ab491a544 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca07464c2636315a8) (by decide) (by decide)

def c175b5438ae8fac3a : Rule (edge c8fca3a800dbf7f26) :=
  labelled_rule c8fca3a800dbf7f26 cf777b0c73b5996f2 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @c21b2ed5daeed159c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdfb5906355145935 : Universal (edge c8fca3a800dbf7f26) 40 :=
  ScoreSeed.by_scores ([c205c1c2a4088dd73, c175b5438ae8fac3a] : List (Rule (edge c8fca3a800dbf7f26))).get 40 18 21 (by decide) c38ee8f03e3a763dd

theorem s102pruned (j e : ℕ) (small : 12+j<22) (enough : s102coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c84d135e71c42620f) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb3c2f40b2161a444 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c51014f9d8e81afeb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5705003c13e702f1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cdc464812a2dc1fc7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce25487b55a73e214 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cfa546fa4023c68e0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6919b75ae73fd1f7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9e29c38417f3764b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c37de5e9635024c67 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c1c129a9d783142ae) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb35a75c0f20b3998 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c6c76d5ce4fc67de1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8f285f425d9ff47b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c3211fa01780bb575) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cefe0bedc074e3cc4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c3a3dd297d25098e2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8fca3a800dbf7f26 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cdfb5906355145935) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c405b62de582deb08 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cc1d04125df940b6d) (by omega)

theorem s102tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s102coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c02053c488708e79f))) (p:=12) (edge c84d135e71c42620f) {11} 3 ⟨s102labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c84d135e71c42620f) {11} (by exact @c6f8cefe3b582f7ee)
    (by omega) (by decide) (fun h => by exact @s102pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s102r0t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 0 0) 29 :=
  SingleCatalog.placed _ c02053c488708e79f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cc5d446fb4e1c517f) (by decide)

theorem s102r1t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 1 0) 31 :=
  SingleCatalog.placed _ c9e40aba7027c6835 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c0419d7388b5dad56) (by decide)

theorem s102r2t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 2 0) 33 :=
  SingleCatalog.placed _ c4124c24d15dbdd22 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c6412e5b3dd4f74b5) (by decide)

def cdb8e321108286137 : Rule (edge c4debc62267e4effe) :=
  labelled_rule c4debc62267e4effe c506505ea77394bb5 c7f7ef47229a26606 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c89418061a48be853) (by decide) (by decide)

def c179ac2329a76dbcf : Rule (edge c4debc62267e4effe) :=
  labelled_rule c4debc62267e4effe c94baab687aa37077 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @cc2558b60acefbb72) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c67880828bb68f2b4 : Universal (edge c4debc62267e4effe) 37 :=
  ScoreSeed.by_scores ([cdb8e321108286137, c6da56840223111a2, c179ac2329a76dbcf] : List (Rule (edge c4debc62267e4effe))).get 37 15 20 (by decide) c741c89f2d81b1372

theorem s102r4t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 4 0) 37 :=
  SingleCatalog.placed _ c4debc62267e4effe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c67880828bb68f2b4) (by decide)

theorem ce4696772336b481c : Universal (edge c95a2785e7073a6e7) 22 :=
  LeafCertificates.relabel c95a2785e7073a6e7 c627a3fdb6c89698e ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]).get true (by decide) (by decide) (by exact @c596cb34613368d3e) (by decide)

def cd94627148925e188 : Rule (edge cd5e29b7ddd1e3e7e) :=
  labelled_rule cd5e29b7ddd1e3e7e c506505ea77394bb5 c95a2785e7073a6e7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce4696772336b481c) (by decide) (by decide)

def caff227bb3313bbc7 : Rule (edge cd5e29b7ddd1e3e7e) :=
  labelled_rule cd5e29b7ddd1e3e7e c94baab687aa37077 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    22 8 (by exact @cc2558b60acefbb72) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

theorem cda20953a00481f61 : Universal (edge cd5e29b7ddd1e3e7e) 39 :=
  ScoreSeed.by_scores ([cd94627148925e188, cfb38e201511693a9, caff227bb3313bbc7] : List (Rule (edge cd5e29b7ddd1e3e7e))).get 39 17 21 (by decide) c812bcd7a7361b546

theorem s102r5t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 5 0) 39 :=
  SingleCatalog.placed _ cd5e29b7ddd1e3e7e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cda20953a00481f61) (by decide)

theorem c269fabfb1b2eedc4 : Universal (edge c55ec8188770de4cc) 23 :=
  LeafCertificates.relabel c55ec8188770de4cc c8d2cb2aadfaa6156 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]).get true (by decide) (by decide) (by exact @c1c6d3172ac3bab7d) (by decide)

def c6d6e5daa59025d9c : Rule (edge cebc90d317a5d7fab) :=
  labelled_rule cebc90d317a5d7fab c506505ea77394bb5 c55ec8188770de4cc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c269fabfb1b2eedc4) (by decide) (by decide)

def c04047b2e713f1f77 : Rule (edge cebc90d317a5d7fab) :=
  labelled_rule cebc90d317a5d7fab c94baab687aa37077 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    22 9 (by exact @cc2558b60acefbb72) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

theorem c6cfc47eb72f122a0 : Universal (edge cebc90d317a5d7fab) 41 :=
  ScoreSeed.by_scores ([c6d6e5daa59025d9c, cda083d72176e5684, c04047b2e713f1f77] : List (Rule (edge cebc90d317a5d7fab))).get 41 19 22 (by decide) cb265b4d6e04348dd

theorem s102r6t0 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 6 0) 41 :=
  SingleCatalog.placed _ cebc90d317a5d7fab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c6cfc47eb72f122a0) (by decide)

theorem s102r0t1 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 0 1) 31 :=
  SingleCatalog.placed _ caad6edc805972b47 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c841d3a6277a62827) (by decide)

theorem s102r1t1 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 1 1) 33 :=
  SingleCatalog.placed _ ce5573e9b1f6f94d0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c2296e9bfd3bc49df) (by decide)

def c3e2bf99257379227 : Rule (edge c58918beb7ac1e88e) :=
  labelled_rule c58918beb7ac1e88e c506505ea77394bb5 cfe9d33497d2029f6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c08360620f4c8ab18) (by decide) (by decide)

theorem cd833086dbd953f68 : Universal (edge c06d264fe9d81e675) 22 :=
  combine_pieces c06d264fe9d81e675 c94baab687aa37077 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @cc2558b60acefbb72) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c36812ea5d9404c54 : Rule (edge c58918beb7ac1e88e) :=
  labelled_rule c58918beb7ac1e88e c06d264fe9d81e675 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    22 6 (by exact @cd833086dbd953f68) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c3d05f94fbe3733cf : Universal (edge c58918beb7ac1e88e) 37 :=
  ScoreSeed.by_scores ([c3e2bf99257379227, c6f9cfbad34b0b6b8, c36812ea5d9404c54] : List (Rule (edge c58918beb7ac1e88e))).get 37 15 20 (by decide) c942da2427f8521ab

theorem s102r3t1 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 3 1) 37 :=
  SingleCatalog.placed _ c58918beb7ac1e88e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c3d05f94fbe3733cf) (by decide)

theorem c4940b8c758f36467 : Universal (edge ca9914bb0b0ff18d4) 22 :=
  LeafCertificates.relabel ca9914bb0b0ff18d4 ca94f7514c0dffee6 ([0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]).get true (by decide) (by decide) (by exact @c764e14f0d720a7a2) (by decide)

def cea801d58f083fc56 : Rule (edge c4d1eb038876dc3bb) :=
  labelled_rule c4d1eb038876dc3bb c506505ea77394bb5 ca9914bb0b0ff18d4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4940b8c758f36467) (by decide) (by decide)

def c97943692bcf4a725 : Rule (edge c4d1eb038876dc3bb) :=
  labelled_rule c4d1eb038876dc3bb c06d264fe9d81e675 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 12, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    22 7 (by exact @cd833086dbd953f68) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c4d32b97286a5e313 : Universal (edge c4d1eb038876dc3bb) 39 :=
  ScoreSeed.by_scores ([cea801d58f083fc56, cd479187f8eac6c6e, c97943692bcf4a725] : List (Rule (edge c4d1eb038876dc3bb))).get 39 17 21 (by decide) c5fdd98f651ccac0f

theorem s102r4t1 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 4 1) 39 :=
  SingleCatalog.placed _ c4d1eb038876dc3bb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c4d32b97286a5e313) (by decide)

theorem s102r0t2 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 0 2) 33 :=
  SingleCatalog.placed _ c922ed9acd3a37a6a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c4595b36dcbfd06eb) (by decide)

theorem c480e612b7d18681b : Universal (edge c2dcd068e344a1671) 22 :=
  combine_pieces c2dcd068e344a1671 c94baab687aa37077 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @cc2558b60acefbb72) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c14c381179a296eb1 : Rule (edge cff0d1f35b74e27db) :=
  labelled_rule cff0d1f35b74e27db c2dcd068e344a1671 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 12, .inl 13, .inr (.inl 3), .inr (.inl 4)]).get
    22 5 (by exact @c480e612b7d18681b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cdd633e69cfa2f7e8 : Universal (edge cff0d1f35b74e27db) 37 :=
  ScoreSeed.by_scores ([c900b94a1f688829c, c5dabf2a6ca65eca2, c14c381179a296eb1] : List (Rule (edge cff0d1f35b74e27db))).get 37 15 20 (by decide) cbefcb2f68b8e1c13

theorem s102r2t2 : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false 2 2) 37 :=
  SingleCatalog.placed _ cff0d1f35b74e27db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cdd633e69cfa2f7e8) (by decide)

theorem s102proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c02053c488708e79f) 12 false r t)
    (29+2*r+2*t+s102cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c02053c488708e79f) 12 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s102cost r t)
  unfold s102cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s102r2t2 R ht
  exact s102tail r t _ (by omega) (by omega) R ht

noncomputable def s102 : SingleCatalog.Site :=
  ⟨"c16-314689652",c02053c488708e79f,12,false,s102cost,1,s102cap,fun r t => by exact @s102proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

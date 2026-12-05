import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x09
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x08
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s46pruned (j e : ℕ) (small : 12+j<20) (enough : s46coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7774c108142d08fe) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c57e9534d0e332c0e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cc164454a4ca5cf1a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c446ca70666ce9443 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9df77af2bbc6049e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cce8b9326f73ebb54 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4ce2f54cf81c8a53) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3fe2389354a2501e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @caaee18469133feef) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac03cb074ef57c62 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c544ecff6ad5c4f4e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbf86097364660359 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c75ee462ea595bfb8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9e3a3ed4fc9a848a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c3a3e011355850528) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1da13ad7749ce3a3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c9d542aee21e330ce) (by omega)

theorem s46tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s46coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c463611812f963506) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c463611812f963506)) (p:=12) (edge c7774c108142d08fe) {11} 3 ⟨s46labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c7774c108142d08fe) {11} (by exact @c931c77baddb88eb7)
    (by omega) (by decide) (fun h => by exact @s46pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c283042f7bdecff0a : Rule (edge c463611812f963506) :=
  labelled_rule c463611812f963506 c29522abef58e09c2 ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @c7a9255f4149c8879) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem c51507b24b36f8631 : Universal (edge c463611812f963506) 29 :=
  ScoreSeed.by_scores ([c3a7de3b9d5115499, c53231b0de102e65c, c283042f7bdecff0a, c705b636c7b0f2486] : List (Rule (edge c463611812f963506))).get 29 13 15 (by decide) (PortOrder.turn_middle (D:=edge c463611812f963506) (E:=edge cc88dac301e1f4b52) (by decide) ca9fe089b57ff5903 (by decide))

theorem s46r0t0 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c463611812f963506 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c51507b24b36f8631) (by decide)

def c8f939fe579af055f : Rule (edge cc35cfd44b9040b1e) :=
  labelled_rule cc35cfd44b9040b1e c506505ea77394bb5 cc5fc4ad2e50f6376 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cba49e1b34654912d) (by decide) (by decide)

theorem ca885b9df4c195701 : Universal (edge cc35cfd44b9040b1e) 31 :=
  PortOrder.by_crossing ([c8f939fe579af055f, cf347a21b7b16ce2f] : List (Rule (edge cc35cfd44b9040b1e))).get ([cfb4a897d4f653cc8] : List (PortOrder.Rule (edge cc35cfd44b9040b1e))).get 31 15 (by decide) (by decide) (by decide)

theorem s46r1t0 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cc35cfd44b9040b1e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ca885b9df4c195701) (by decide)

theorem s46r4t0 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cc4001978e34f18dd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0a240c3ada8eaa65) (by decide)

def cf421e91a03e24795 : Rule (edge c95da19c4fa4ccf22) :=
  labelled_rule c95da19c4fa4ccf22 c506505ea77394bb5 c7a82916e4c599249 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cec6a7ea525e99ec7) (by decide) (by decide)

theorem cfe017f06343d432a : Universal (edge c95da19c4fa4ccf22) 31 :=
  PortOrder.by_crossing ([cf421e91a03e24795, c9fd770a20865a9bc] : List (Rule (edge c95da19c4fa4ccf22))).get ([ceeee18ce2313f9da] : List (PortOrder.Rule (edge c95da19c4fa4ccf22))).get 31 15 (by decide) (by decide) (by decide)

theorem s46r0t1 : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c95da19c4fa4ccf22 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cfe017f06343d432a) (by decide)

theorem s46proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c463611812f963506) 12 true r t)
    (29+2*r+2*t+s46cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c463611812f963506) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s46cost r t)
  unfold s46cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s46r0t2 R ht
  exact s46tail r t _ (by omega) (by omega) R ht

noncomputable def s46 : SingleCatalog.Site :=
  ⟨"c16-125423870",c463611812f963506,12,true,s46cost,0,s46cap,fun r t => by exact @s46proved r t⟩

theorem cd5f09f2426bc440b : Universal (edge cb07557dc15f181a5) 28 :=
  by_window ([c169a1508b2e51afd, c8f1892b047facfec] : List (Rule (edge cb07557dc15f181a5))).get 28 0 12 (by decide) (by decide)

theorem s51pruned (j e : ℕ) (small : 12+j<18) (enough : s51coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c6ff6860c2d07fded) {9} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0ec309e09043e3c6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c8591d8620cc1754a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c94ad71f6e8c1ece8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4737bd7c0142acc2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb07557dc15f181a5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd5f09f2426bc440b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbfb7561320a49b1c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c3cf40d825bbd66c2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c32b11e0acf1f62c9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c94bfb3d25f385392) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c156335959141815c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cdd8bda108191e0a9) (by omega)

theorem s51tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s51coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge cc0d9b25723626873))) (p:=10) (edge c6ff6860c2d07fded) {9} 3 ⟨s51labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c6ff6860c2d07fded) {9} (by exact @c30ea96535ebe7a81)
    (by omega) (by decide) (fun h => by exact @s51pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({9} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def cb145bdd821269916 : Rule (edge c8d50d4c9498fa99f) :=
  labelled_rule c8d50d4c9498fa99f cde095661d1729f52 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @c3d115364057b6080) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cfb9d6b001199000a : Universal (edge c8d50d4c9498fa99f) 21 :=
  by_window ([cc57330c1b1b5712a, ca392633a120c0fb8, cb145bdd821269916] : List (Rule (edge c8d50d4c9498fa99f))).get 21 9 0 (by decide) (by decide)

def c780ff668b1a93bbd : Rule (edge c8274495e29ecdcee) :=
  labelled_rule c8274495e29ecdcee c8d50d4c9498fa99f c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 0 (by exact @cfb9d6b001199000a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c61715626da3cea3d : Universal (edge c8274495e29ecdcee) 24 :=
  by_window ([c547ede830b9fa5b1, c780ff668b1a93bbd, cc7ed8e3425104ac6, cd1ba6f5a3397c03f] : List (Rule (edge c8274495e29ecdcee))).get 24 11 0 (by decide) (by decide)

def caf5d66a004507a4b : Rule (edge cc0d9b25723626873) :=
  labelled_rule cc0d9b25723626873 c8274495e29ecdcee c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 0 (by exact @c61715626da3cea3d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce2c426f582da4155 : Universal (edge cc0d9b25723626873) 29 :=
  by_window ([cd773b4f9306aba7c, caf5d66a004507a4b] : List (Rule (edge cc0d9b25723626873))).get 29 13 0 (by decide) (by decide)

theorem s51r0t0 : Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false 0 0) 29 :=
  SingleCatalog.placed _ cc0d9b25723626873 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce2c426f582da4155) (by decide)

theorem cede74d6862aab972 : Universal (edge c2215c5544dec5b99) 18 :=
  by_window ([cd8dffd8dc435f885, c07dfa5133c891df7, c1c0163665749b91f, cff72a42d269794ff] : List (Rule (edge c2215c5544dec5b99))).get 18 9 0 (by decide) (by decide)

def ca57ea66a055f012d : Rule (edge cf678f34065282235) :=
  labelled_rule cf678f34065282235 c2215c5544dec5b99 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 0 (by exact @cede74d6862aab972) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc79c5ddf0a235808 : Universal (edge cf678f34065282235) 20 :=
  by_window ([c698ef9c782e3b6d8, cb7895463c2c01ebd, ca57ea66a055f012d, ccc3ac8617d497e70] : List (Rule (edge cf678f34065282235))).get 20 9 0 (by decide) (by decide)

def ced8bdb70d9162d20 : Rule (edge c2a426a65056976c4) :=
  labelled_rule c2a426a65056976c4 cf678f34065282235 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11, .inl 12, .inl 13]).get
    20 0 (by exact @cc79c5ddf0a235808) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c52a693e166e63d31 : Universal (edge c2a426a65056976c4) 22 :=
  by_window ([c97a5c9aeae6ed633, cc70e9fb13e92bb7f, ced8bdb70d9162d20, c0503e42e8a9b10f4] : List (Rule (edge c2a426a65056976c4))).get 22 11 0 (by decide) (by decide)

def c6eb9cbbd26ec24bb : Rule (edge c4425b47496b47a1c) :=
  labelled_rule c4425b47496b47a1c c2a426a65056976c4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 0 (by exact @c52a693e166e63d31) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd093aec3d46982b4 : Universal (edge c4425b47496b47a1c) 26 :=
  by_window ([cd7b18e0e448f58a6, c6eb9cbbd26ec24bb, cc3f79ed64b448636] : List (Rule (edge c4425b47496b47a1c))).get 26 13 0 (by decide) (by decide)

def c72b9870b190129f5 : Rule (edge ca8491d4600c33357) :=
  labelled_rule ca8491d4600c33357 c4425b47496b47a1c c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inr ()), .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 0 (by exact @cd093aec3d46982b4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c66765531387a89fa : Universal (edge ca8491d4600c33357) 31 :=
  by_window ([cdc801104bc8cf077, c72b9870b190129f5] : List (Rule (edge ca8491d4600c33357))).get 31 15 0 (by decide) (by decide)

theorem s51r1t0 : Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false 1 0) 31 :=
  SingleCatalog.placed _ ca8491d4600c33357 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c66765531387a89fa) (by decide)

theorem c79de9962a1c37fa7 : Universal (edge cd4805e5ff359b553) 23 :=
  by_window ([ce1c6f2a0dcc6ab1b, c69317e589a479a09, c09ed68cf6b9e94b4, c7b49f2a5d425be45] : List (Rule (edge cd4805e5ff359b553))).get 23 9 3 (by decide) (by decide)

def c7bf0c46996617e46 : Rule (edge cf5a7b73e36b17cf4) :=
  labelled_rule cf5a7b73e36b17cf4 cd4805e5ff359b553 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    23 0 (by exact @c79de9962a1c37fa7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6772ff7eb06b5cbb : Universal (edge cf5a7b73e36b17cf4) 27 :=
  by_window ([c4ec9ae9ca391b72a, c959894c90d7d9636, c7bf0c46996617e46, cb376ecb301b4fed5] : List (Rule (edge cf5a7b73e36b17cf4))).get 27 11 0 (by decide) (by decide)

def cfbf8e84d50e95811 : Rule (edge cb634303044b604c9) :=
  labelled_rule cb634303044b604c9 cf5a7b73e36b17cf4 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    27 0 (by exact @c6772ff7eb06b5cbb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4e3ce4193e995ea5 : Universal (edge cb634303044b604c9) 33 :=
  by_window ([cfb787baac11ce2d4, cfbf8e84d50e95811, ce7278afd67c29e0d] : List (Rule (edge cb634303044b604c9))).get 33 13 0 (by decide) (by decide)

theorem s51r2t0 : Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false 2 0) 33 :=
  SingleCatalog.placed _ cb634303044b604c9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4e3ce4193e995ea5) (by decide)

theorem c21817c22765fdd5c : Universal (edge c8e4d28b7fe012362) 31 :=
  by_window ([c45c24992597b0310, c2b33261435e8cc70, cff9c7fd7270fd38a] : List (Rule (edge c8e4d28b7fe012362))).get 31 13 3 (by decide) (by decide)

theorem s51r0t1 : Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false 0 1) 31 :=
  SingleCatalog.placed _ c8e4d28b7fe012362 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c21817c22765fdd5c) (by decide)

theorem s51proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cc0d9b25723626873) 10 false r t)
    (29+2*r+2*t+s51cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cc0d9b25723626873) 10 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s51cost r t)
  unfold s51cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s51r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s51r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s51r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s51r0t1 R ht
  exact s51tail r t _ (by omega) (by omega) R ht

noncomputable def s51 : SingleCatalog.Site :=
  ⟨"c16-131299267",cc0d9b25723626873,10,false,s51cost,0,s51cap,fun r t => by exact @s51proved r t⟩

theorem ca3269b414f7c2299 : Universal (edge cbf5fe1dd095469af) 18 :=
  by_window ([ca64473e8514e9596, ced32646754033d21] : List (Rule (edge cbf5fe1dd095469af))).get 18 0 9 (by decide) (by decide)

theorem c61f750f5a40b9f34 : Universal (edge c8e05310d2346afdc) 18 :=
  combine_pieces c8e05310d2346afdc cbf5fe1dd095469af c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @ca3269b414f7c2299) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5408a83ef851cec8 : Rule (edge cf38f8d999d94dab0) :=
  labelled_rule cf38f8d999d94dab0 c506505ea77394bb5 c8e05310d2346afdc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c61f750f5a40b9f34) (by decide) (by decide)

theorem c821d6ed3e3f571f3 : Universal (edge cf38f8d999d94dab0) 28 :=
  by_window ([cc6ac0a1506d51f8d, c5408a83ef851cec8] : List (Rule (edge cf38f8d999d94dab0))).get 28 0 13 (by decide) (by decide)

theorem s52pruned (j e : ℕ) (small : 12+j<18) (enough : s52coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cbf5fe1dd095469af) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c878620e7643a5dd2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c67ba475fa0fdb844) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cad497245035b6926 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ccc8ca2d1d7f9046d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf38f8d999d94dab0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c821d6ed3e3f571f3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4852a6818746e37b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c3ec97cb8334db1ed) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdbfc372257078bf0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c8cce2db16b491aa0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caf303588d1f6306b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c8ed9d0f31b4f2e84) (by omega)

theorem s52tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s52coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ca1e80512c196b767)) (p:=7) (edge cbf5fe1dd095469af) {1} 3 ⟨s52labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge cbf5fe1dd095469af) {1} (by exact @ca3269b414f7c2299)
    (by omega) (by decide) (fun h => by exact @s52pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c94705396410fced3 : Universal (edge c52e69f9f4d98023e) 16 :=
  by_window ([c3cc0d6052b0388a1, c4d92453d4cd9918c, c454e1f2dad358700, c4f150a3618436207] : List (Rule (edge c52e69f9f4d98023e))).get 16 0 8 (by decide) (by decide)

def c1df93de8573dc353 : Rule (edge cb817cf09e77c2a8f) :=
  labelled_rule cb817cf09e77c2a8f c506505ea77394bb5 c52e69f9f4d98023e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c94705396410fced3) (by decide) (by decide)

theorem c714bbba75a16a033 : Universal (edge cb817cf09e77c2a8f) 19 :=
  by_window ([c502b9cc62d2bb998, c1df93de8573dc353] : List (Rule (edge cb817cf09e77c2a8f))).get 19 0 9 (by decide) (by decide)

def cad4b9b0d74411f2a : Rule (edge c5d2171ca759008bb) :=
  labelled_rule c5d2171ca759008bb c506505ea77394bb5 cb817cf09e77c2a8f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c714bbba75a16a033) (by decide) (by decide)

theorem c4eb3351f674963f3 : Universal (edge c5d2171ca759008bb) 22 :=
  by_window ([ceb907fd1d1008096, cad4b9b0d74411f2a] : List (Rule (edge c5d2171ca759008bb))).get 22 0 11 (by decide) (by decide)

def cfc7f73b3b42d3abf : Rule (edge cabb41a9a5cfefbea) :=
  labelled_rule cabb41a9a5cfefbea c506505ea77394bb5 c5d2171ca759008bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4eb3351f674963f3) (by decide) (by decide)

theorem c35f94893c008654f : Universal (edge cabb41a9a5cfefbea) 25 :=
  ScoreSeed.by_scores ([cdfd02cca534e45ea, c87b8c6e3ebc51495, cfc7f73b3b42d3abf] : List (Rule (edge cabb41a9a5cfefbea))).get 25 9 13 (by decide) (PortOrder.turn_middle (D:=edge cabb41a9a5cfefbea) (E:=edge c661bb283b3ac4261) (by decide) c701b9535fa3cf484 (by decide))

def cfb979619630dcc96 : Rule (edge ca1e80512c196b767) :=
  labelled_rule ca1e80512c196b767 c506505ea77394bb5 cabb41a9a5cfefbea ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c35f94893c008654f) (by decide) (by decide)

theorem cb45eeb17fae85146 : Universal (edge ca1e80512c196b767) 29 :=
  PortOrder.by_crossing ([cb104424503558d4a, c569d70371b52e995, cfb979619630dcc96] : List (Rule (edge ca1e80512c196b767))).get ([c35993d937270bd83, cf161be623ed705e0] : List (PortOrder.Rule (edge ca1e80512c196b767))).get 29 14 (by decide) (by decide) (by decide)

theorem s52r0t0 : Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true 0 0) 29 :=
  SingleCatalog.placed _ ca1e80512c196b767 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb45eeb17fae85146) (by decide)

theorem c055cce73dd7f0354 : Universal (edge c808644a5b44807d3) 18 :=
  LeafCertificates.relabel c808644a5b44807d3 cbf5fe1dd095469af ([0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 6]).get false (by decide) (by decide) (by exact @ca3269b414f7c2299) (by decide)

def c5448278bbe2f816e : Rule (edge cee6b8c61184a0da1) :=
  labelled_rule cee6b8c61184a0da1 c4038fb9b25c265fd c808644a5b44807d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c055cce73dd7f0354) (by decide) (by decide)

theorem c5305fa9ae3add294 : Universal (edge c140f349feb01169e) 19 :=
  LeafCertificates.relabel c140f349feb01169e cb817cf09e77c2a8f ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 7]).get false (by decide) (by decide) (by exact @c714bbba75a16a033) (by decide)

def cf7c27ecd63951e43 : Rule (edge c76d0eaa7bcadf9f6) :=
  labelled_rule c76d0eaa7bcadf9f6 c506505ea77394bb5 c140f349feb01169e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c5305fa9ae3add294) (by decide) (by decide)

theorem c378d8d76a423ad6b : Universal (edge c76d0eaa7bcadf9f6) 22 :=
  by_window ([c344194cd174888d8, cf7c27ecd63951e43] : List (Rule (edge c76d0eaa7bcadf9f6))).get 22 0 11 (by decide) (by decide)

def c9048540a9281ace6 : Rule (edge c4428835eb7f6d7ae) :=
  labelled_rule c4428835eb7f6d7ae c506505ea77394bb5 c76d0eaa7bcadf9f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c378d8d76a423ad6b) (by decide) (by decide)

def cdb492ba6ab5ee177 : Rule (edge c4428835eb7f6d7ae) :=
  labelled_rule c4428835eb7f6d7ae c318e866e782d32cc c808644a5b44807d3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c055cce73dd7f0354) (by decide) (by decide)

theorem c08f4a16ccd9eafff : Universal (edge c4428835eb7f6d7ae) 24 :=
  ScoreSeed.by_scores ([cfd0d865f5f2791c6, cf8659496918ff225, c9048540a9281ace6, cdb492ba6ab5ee177] : List (Rule (edge c4428835eb7f6d7ae))).get 24 9 12 (by decide) (PortOrder.turn_middle (D:=edge c4428835eb7f6d7ae) (E:=edge c8ab329efb41824e4) (by decide) c06882ba0520fa6e3 (by decide))

def cd151bf78de316a82 : Rule (edge c6c0359ca56061e56) :=
  labelled_rule c6c0359ca56061e56 c506505ea77394bb5 c4428835eb7f6d7ae ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c08f4a16ccd9eafff) (by decide) (by decide)

theorem cf108f6d62c5f1f4a : Universal (edge c6c0359ca56061e56) 27 :=
  ScoreSeed.by_scores ([cc11c06b6c1adaefb, c1571113f4f5342b3, cd151bf78de316a82] : List (Rule (edge c6c0359ca56061e56))).get 27 10 15 (by decide) (PortOrder.turn_middle (D:=edge c6c0359ca56061e56) (E:=edge c5ec9831870832692) (by decide) c141f36dc3a7be4ae (by decide))

def c5e22352ace99668e : Rule (edge cee6b8c61184a0da1) :=
  labelled_rule cee6b8c61184a0da1 c506505ea77394bb5 c6c0359ca56061e56 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cf108f6d62c5f1f4a) (by decide) (by decide)

theorem c41fcd770d4f2e1dd : Universal (edge cee6b8c61184a0da1) 31 :=
  PortOrder.by_crossing ([c0d99bcd8e3fffdc2, c5448278bbe2f816e, c5e22352ace99668e] : List (Rule (edge cee6b8c61184a0da1))).get ([c107b7dbf3f3848dd, c7050e509b8eae755] : List (PortOrder.Rule (edge cee6b8c61184a0da1))).get 31 15 (by decide) (by decide) (by decide)

theorem s52r1t0 : Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true 1 0) 31 :=
  SingleCatalog.placed _ cee6b8c61184a0da1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c41fcd770d4f2e1dd) (by decide)

theorem c4e69fe9d216216ec : Universal (edge c4de90a82d80b9d72) 20 :=
  by_window ([c54b69b66e555c588, c55032e326da84bf7, cc896dcfa81eca5ac] : List (Rule (edge c4de90a82d80b9d72))).get 20 0 9 (by decide) (by decide)

def c18735c62369667de : Rule (edge c2081be6c3342476f) :=
  labelled_rule c2081be6c3342476f c4038fb9b25c265fd c4de90a82d80b9d72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c4e69fe9d216216ec) (by decide) (by decide)

theorem c39515e3b40bd0812 : Universal (edge c1a4bcc8b0099ac06) 18 :=
  LeafCertificates.relabel c1a4bcc8b0099ac06 cd62e6cfcda2dc196 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 10, 9, 11, 12]).get false (by decide) (by decide) (by exact @cfada12590cdbe0de) (by decide)

def c8bd976a250bf5a2f : Rule (edge c18d5312e3de6c4a3) :=
  labelled_rule c18d5312e3de6c4a3 c333a878e83ea8d96 c1a4bcc8b0099ac06 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c39515e3b40bd0812) (by decide) (by decide)

theorem cd31ecdb6d006620d : Universal (edge ca82861f7373f361d) 15 :=
  combine_pieces ca82861f7373f361d c60de26f2761f23b1 c1fbf6d32ad0cb882 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inl 8, .inl 9]).get
    15 2 (by exact @c567b62ebf8bbd1ab) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

def c63be587498cc1a4c : Rule (edge c33a35e3c4582faf6) :=
  labelled_rule c33a35e3c4582faf6 c333a878e83ea8d96 ca82861f7373f361d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 0, .inl 1, .inl 2, .inr (.inl 10), .inr (.inl 11)]).get
    3 15 (by exact @c23283b870e88006f) (by exact @cd31ecdb6d006620d) (by decide) (by decide)

def cd29ad6f6febe7d4f : Rule (edge cb91d511b029a6c10) :=
  labelled_rule cb91d511b029a6c10 c333a878e83ea8d96 c332f64c01f4969e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    3 13 (by exact @c23283b870e88006f) (by exact @c55504e17443461a4) (by decide) (by decide)

def c04e53d772ea7a821 : Rule (edge ca8f603db5adbf04d) :=
  labelled_rule ca8f603db5adbf04d c318e866e782d32cc c332f64c01f4969e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10)]).get
    2 13 (by exact @cdc2b1b079392c4a9) (by exact @c55504e17443461a4) (by decide) (by decide)

def c63f0a814ece343d7 : Rule (edge c763d69b6f3ddaec2) :=
  labelled_rule c763d69b6f3ddaec2 c4781a4657d72e7b6 c332f64c01f4969e8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 0, .inr (.inl 9), .inr (.inl 10)]).get
    1 13 (by exact @cd06fbaed28e3fe49) (by exact @c55504e17443461a4) (by decide) (by decide)

theorem cdaacbd7c1b710102 : Universal (edge c763d69b6f3ddaec2) 18 :=
  by_window ([c63f0a814ece343d7, cc21091141f1b8204, c92c46bc136ff1798] : List (Rule (edge c763d69b6f3ddaec2))).get 18 0 9 (by decide) (by decide)

def cb4023758c469c00d : Rule (edge ca8f603db5adbf04d) :=
  labelled_rule ca8f603db5adbf04d c506505ea77394bb5 c763d69b6f3ddaec2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cdaacbd7c1b710102) (by decide) (by decide)

theorem cb0d6ea3def69f5d6 : Universal (edge ca8f603db5adbf04d) 20 :=
  by_window ([c04e53d772ea7a821, c30886ee91834bbc3, cb4023758c469c00d] : List (Rule (edge ca8f603db5adbf04d))).get 20 0 10 (by decide) (by decide)

def c6fe43d360ee55088 : Rule (edge cb91d511b029a6c10) :=
  labelled_rule cb91d511b029a6c10 c506505ea77394bb5 ca8f603db5adbf04d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cb0d6ea3def69f5d6) (by decide) (by decide)

theorem c9dc2ceb181c24927 : Universal (edge cb91d511b029a6c10) 24 :=
  by_window ([cd29ad6f6febe7d4f, c6fe43d360ee55088, c085f0d3bc44c74c0] : List (Rule (edge cb91d511b029a6c10))).get 24 0 12 (by decide) (by decide)

def c26f5da4b61ac9312 : Rule (edge c33a35e3c4582faf6) :=
  labelled_rule c33a35e3c4582faf6 c506505ea77394bb5 cb91d511b029a6c10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c9dc2ceb181c24927) (by decide) (by decide)

def c80a28591d3283126 : Rule (edge c33a35e3c4582faf6) :=
  labelled_rule c33a35e3c4582faf6 c318e866e782d32cc c4de90a82d80b9d72 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 20 (by exact @cdc2b1b079392c4a9) (by exact @c4e69fe9d216216ec) (by decide) (by decide)

theorem cb2ff372acccd5e88 : Universal (edge c33a35e3c4582faf6) 26 :=
  ScoreSeed.by_scores ([cd694213fc865d49a, c63be587498cc1a4c, c26f5da4b61ac9312, c80a28591d3283126, cb2747df1657c0c4c] : List (Rule (edge c33a35e3c4582faf6))).get 26 10 13 (by decide) (PortOrder.turn_middle (D:=edge c33a35e3c4582faf6) (E:=edge ca3e49a30fe8473a7) (by decide) c2dd169b53bb0791c (by decide))

def c059a96ec7175e90b : Rule (edge c18d5312e3de6c4a3) :=
  labelled_rule c18d5312e3de6c4a3 c506505ea77394bb5 c33a35e3c4582faf6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cb2ff372acccd5e88) (by decide) (by decide)

theorem c870a898abe2b70e7 : Universal (edge cce166bf101165298) 17 :=
  by_window ([ca8f6afcaaf8e8dc3, c414de933fdd31611] : List (Rule (edge cce166bf101165298))).get 17 0 7 (by decide) (by decide)

def c473e88fb344efe91 : Rule (edge c18d5312e3de6c4a3) :=
  labelled_rule c18d5312e3de6c4a3 c23c160a343dda29e cce166bf101165298 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 3, .inl 4]).get
    5 17 (by exact @c3eac7d81e22cfc6b) (by exact @c870a898abe2b70e7) (by decide) (by decide)

theorem c99d9543cb16a66fe : Universal (edge c18d5312e3de6c4a3) 29 :=
  ScoreSeed.by_scores ([c5827a59e477c2350, c8bd976a250bf5a2f, c059a96ec7175e90b, c473e88fb344efe91] : List (Rule (edge c18d5312e3de6c4a3))).get 29 11 16 (by decide) (PortOrder.turn_middle (D:=edge c18d5312e3de6c4a3) (E:=edge c16d2c70af4a12bcb) (by decide) c823b945f0aa15c68 (by decide))

def cedf42d0a40623f0b : Rule (edge c2081be6c3342476f) :=
  labelled_rule c2081be6c3342476f c506505ea77394bb5 c18d5312e3de6c4a3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @c99d9543cb16a66fe) (by decide) (by decide)

def c7e9ea4fdbe29b44e : Rule (edge c2081be6c3342476f) :=
  labelled_rule c2081be6c3342476f c23c160a343dda29e cbf5fe1dd095469af ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 18 (by exact @c3eac7d81e22cfc6b) (by exact @ca3269b414f7c2299) (by decide) (by decide)

theorem c4929c10f8d5f68ae : Universal (edge c2081be6c3342476f) 33 :=
  PortOrder.by_crossing ([c0b9b465269135833, c18735c62369667de, cedf42d0a40623f0b, c7e9ea4fdbe29b44e] : List (Rule (edge c2081be6c3342476f))).get ([c661bed10b7c026f2, cda4a60f7b52d2608] : List (PortOrder.Rule (edge c2081be6c3342476f))).get 33 16 (by decide) (by decide) (by decide)

theorem s52r2t0 : Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true 2 0) 33 :=
  SingleCatalog.placed _ c2081be6c3342476f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c4929c10f8d5f68ae) (by decide)

def c7856ebbbe9a14ea2 : Rule (edge c0efbe2632441446c) :=
  labelled_rule c0efbe2632441446c c506505ea77394bb5 cc4fa8f2c15883cef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cbae2c3b9e2547a96) (by decide) (by decide)

theorem c1143765b5f0248a5 : Universal (edge c0efbe2632441446c) 16 :=
  by_window ([cac91194eae2424c1, c7856ebbbe9a14ea2, c59fcc298fd564337] : List (Rule (edge c0efbe2632441446c))).get 16 0 8 (by decide) (by decide)

def c6ce2847af204cd14 : Rule (edge cb77767c03f3cefa3) :=
  labelled_rule cb77767c03f3cefa3 c506505ea77394bb5 c0efbe2632441446c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c1143765b5f0248a5) (by decide) (by decide)

theorem cb8bd0b21eb46eccd : Universal (edge cb77767c03f3cefa3) 18 :=
  by_window ([c0c1131d00cdc204b, cd1240af4576a7664, c6ce2847af204cd14] : List (Rule (edge cb77767c03f3cefa3))).get 18 0 9 (by decide) (by decide)

def c80bc7822b809549a : Rule (edge cdcf44ea277c4b13e) :=
  labelled_rule cdcf44ea277c4b13e c506505ea77394bb5 cb77767c03f3cefa3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cb8bd0b21eb46eccd) (by decide) (by decide)

theorem c2e62864bd6d4e213 : Universal (edge cdcf44ea277c4b13e) 21 :=
  ScoreSeed.by_scores ([c3bec4960da5d3f8e, c7071a8fe0405cba9, c80bc7822b809549a] : List (Rule (edge cdcf44ea277c4b13e))).get 21 8 10 (by decide) cbe49ce8e20010bb6

def c1c3413518fc43fd9 : Rule (edge c4dc6f74d59841595) :=
  labelled_rule c4dc6f74d59841595 c506505ea77394bb5 cdcf44ea277c4b13e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c2e62864bd6d4e213) (by decide) (by decide)

theorem cfc36ac9e15ad7307 : Universal (edge c4dc6f74d59841595) 24 :=
  ScoreSeed.by_scores ([cf2700bd778c514dd, c4970d275b4ebb5f8, c1c3413518fc43fd9] : List (Rule (edge c4dc6f74d59841595))).get 24 9 12 (by decide) cfa9568e3cb577831

def ceb7ccf06564168c3 : Rule (edge ca8247a09ef3a801e) :=
  labelled_rule ca8247a09ef3a801e c506505ea77394bb5 c4dc6f74d59841595 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cfc36ac9e15ad7307) (by decide) (by decide)

theorem cff1bbd3c226c29ae : Universal (edge ca8247a09ef3a801e) 27 :=
  ScoreSeed.by_scores ([caeb6ab12f82bf1ea, c8d1fbb23f550c423, ceb7ccf06564168c3] : List (Rule (edge ca8247a09ef3a801e))).get 27 10 14 (by decide) ca68294af4062cd45

def cfee6134c7e560f90 : Rule (edge c9df8a8c6a7ac6fcf) :=
  labelled_rule c9df8a8c6a7ac6fcf c506505ea77394bb5 ca8247a09ef3a801e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cff1bbd3c226c29ae) (by decide) (by decide)

theorem ccae85ee6dc25becf : Universal (edge c9df8a8c6a7ac6fcf) 31 :=
  PortOrder.by_crossing ([c05f0c557f0d6bde2, c5df98fa85490ad70, cfee6134c7e560f90] : List (Rule (edge c9df8a8c6a7ac6fcf))).get ([cc2f73feb845a6849, ccbd28c2330109b6d] : List (PortOrder.Rule (edge c9df8a8c6a7ac6fcf))).get 31 15 (by decide) (by decide) (by decide)

theorem s52r0t1 : Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true 0 1) 31 :=
  SingleCatalog.placed _ c9df8a8c6a7ac6fcf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ccae85ee6dc25becf) (by decide)

theorem s52proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ca1e80512c196b767) 7 true r t)
    (29+2*r+2*t+s52cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ca1e80512c196b767) 7 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s52cost r t)
  unfold s52cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s52r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s52r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s52r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s52r0t1 R ht
  exact s52tail r t _ (by omega) (by omega) R ht

noncomputable def s52 : SingleCatalog.Site :=
  ⟨"c16-131459831",ca1e80512c196b767,7,true,s52cost,0,s52cap,fun r t => by exact @s52proved r t⟩

def c6b53a54b99ded320 : Rule (edge c158487cc9ef061db) :=
  labelled_rule c158487cc9ef061db c506505ea77394bb5 c55ba77bde28755d0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cab581ec4ab1c0b29) (by decide) (by decide)

theorem cb43e9c01543959ae : Universal (edge c158487cc9ef061db) 21 :=
  ScoreSeed.by_scores ([cb200f5889c877146, c2067513ce1a2aab6, c6b53a54b99ded320] : List (Rule (edge c158487cc9ef061db))).get 21 9 11 (by decide) (PortOrder.turn_middle (D:=edge c158487cc9ef061db) (E:=edge c7e41a91ea6e72c54) (by decide) c797e384ac60ac8ef (by decide))

theorem cbcb4b36f15939c27 : Universal (edge ce7b3ced503c43056) 21 :=
  combine_pieces ce7b3ced503c43056 c158487cc9ef061db c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    21 2 (by exact @cb43e9c01543959ae) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c6e6711ae3becb2c7 : Rule (edge c5833cd34e58f882a) :=
  labelled_rule c5833cd34e58f882a c506505ea77394bb5 ce7b3ced503c43056 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cbcb4b36f15939c27) (by decide) (by decide)

theorem c51f1bc47da10c04c : Universal (edge c5833cd34e58f882a) 28 :=
  ScoreSeed.by_scores ([ce1593087fb866370, c3ae1292b842312ea, c6e6711ae3becb2c7] : List (Rule (edge c5833cd34e58f882a))).get 28 13 15 (by decide) cfbc5147094a4c219

theorem s108pruned (j e : ℕ) (small : 12+j<21) (enough : s108coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c158487cc9ef061db) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1a78fc991cb1faf1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c124ab027531f7844) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cccf4c8922b5b40aa (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ca6f37abaa3a1ee31) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5833cd34e58f882a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c51f1bc47da10c04c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4154a6b8cd80eea7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c474456da6612b376) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c65c8f318a33679f6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c8ac65205eb8ebfb2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0c95a66e5d3e1821 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c8d28b9870ae4df08) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4dfb66a099a66137 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ce799642127eafc24) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cca051a654d5b6232 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cf1028f0903fe4c41) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2e4df2e4f801837e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cc7551be833ad9838) (by omega)

theorem s108tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s108coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cb0d6459fdaad2512)) (p:=12) (edge c158487cc9ef061db) {0} 3 ⟨s108labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c158487cc9ef061db) {0} (by exact @cb43e9c01543959ae)
    (by omega) (by decide) (fun h => by exact @s108pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cd91e8f6f3aff9e70 : Universal (edge c58ae9fab723a4f9f) 18 :=
  ScoreSeed.by_scores ([c8eee1a75b92de047, c0fe3de7efda5ac0e, c43c0d958df258d86, c542f33d4ff002905] : List (Rule (edge c58ae9fab723a4f9f))).get 18 8 9 (by decide) ce67489b542abb6fa

theorem c4cd1c2b546b23c45 : Universal (edge cd3ad99aa9712c0fa) 18 :=
  combine_pieces cd3ad99aa9712c0fa c58ae9fab723a4f9f c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @cd91e8f6f3aff9e70) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c63bcdcbc57fac8d5 : Rule (edge cb0d6459fdaad2512) :=
  labelled_rule cb0d6459fdaad2512 c506505ea77394bb5 cd3ad99aa9712c0fa ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c4cd1c2b546b23c45) (by decide) (by decide)

theorem c77a7793dc875a6f1 : Universal (edge cb0d6459fdaad2512) 29 :=
  ScoreSeed.by_scores ([cef5bb8a043aeaed1, cd8dbec7acaf301b7, c63bcdcbc57fac8d5] : List (Rule (edge cb0d6459fdaad2512))).get 29 12 15 (by decide) cc3b77eff1a3c6214

theorem s108r0t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cb0d6459fdaad2512 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c77a7793dc875a6f1) (by decide)

def c006a13468a46e094 : Rule (edge c9fd9da05ee007812) :=
  labelled_rule c9fd9da05ee007812 c4781a4657d72e7b6 c4d38ca1816de3c07 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c58337e02ffb9d217) (by decide) (by decide)

theorem c3480498b050c8716 : Universal (edge c99dc6abe2628af2e) 19 :=
  ScoreSeed.by_scores ([c649a87e95036352e, c174367516e618ccb, ccd94c57ad5892655, c86bd8b82e0eea7b8] : List (Rule (edge c99dc6abe2628af2e))).get 19 8 9 (by decide) c080395a6ffc1f382

theorem c020c6ee6d6e7b857 : Universal (edge c4a2afdb06803b1f3) 19 :=
  combine_pieces c4a2afdb06803b1f3 c99dc6abe2628af2e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 6 (by exact @c3480498b050c8716) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c17f226e75b4807fa : Rule (edge c9fd9da05ee007812) :=
  labelled_rule c9fd9da05ee007812 c506505ea77394bb5 c4a2afdb06803b1f3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c020c6ee6d6e7b857) (by decide) (by decide)

theorem cfbbd83794100d0c8 : Universal (edge c9fd9da05ee007812) 31 :=
  ScoreSeed.by_scores ([c6b9ac7f1b7eb1cca, c006a13468a46e094, c17f226e75b4807fa] : List (Rule (edge c9fd9da05ee007812))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge c9fd9da05ee007812) (E:=edge c92a6c00c7ea897e9) (by decide) c25c5978771397392 (by decide))

theorem s108r1t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c9fd9da05ee007812 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cfbbd83794100d0c8) (by decide)

theorem ce926d55edffa2a42 : Universal (edge cfaee3d3f50457cf6) 20 :=
  by_window ([c34c04da9415a73b2, c04f35a1cb2ee217b, c43ccf95a4a6af434] : List (Rule (edge cfaee3d3f50457cf6))).get 20 0 10 (by decide) (by decide)

theorem c8a759e70248afaec : Universal (edge cc123f3f920bc60f9) 20 :=
  combine_pieces cc123f3f920bc60f9 cfaee3d3f50457cf6 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @ce926d55edffa2a42) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c024da9afc73acf7f : Rule (edge c7e5217d42cbeb85a) :=
  labelled_rule c7e5217d42cbeb85a c506505ea77394bb5 cc123f3f920bc60f9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8a759e70248afaec) (by decide) (by decide)

theorem cb1b82c63090e1e36 : Universal (edge c7e5217d42cbeb85a) 33 :=
  ScoreSeed.by_scores ([c31d3b58ac3ee8e62, c024da9afc73acf7f] : List (Rule (edge c7e5217d42cbeb85a))).get 33 13 19 (by decide) (PortOrder.turn_middle (D:=edge c7e5217d42cbeb85a) (E:=edge c96c60b3fbf253743) (by decide) cbf130371b6ddd031 (by decide))

theorem s108r2t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c7e5217d42cbeb85a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb1b82c63090e1e36) (by decide)

theorem c7bf91757858342b0 : Universal (edge c88a905ceeba49742) 20 :=
  combine_pieces c88a905ceeba49742 c79f1ce3d39a5e62d c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c45017f9427f666cc) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c28ab860f53917dd2 : Rule (edge c74fa1f5587404f1d) :=
  labelled_rule c74fa1f5587404f1d c506505ea77394bb5 c88a905ceeba49742 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c7bf91757858342b0) (by decide) (by decide)

theorem ce39c40964f09e8b4 : Universal (edge c74fa1f5587404f1d) 35 :=
  ScoreSeed.by_scores ([c28ab860f53917dd2, c278a42f1ba51d056] : List (Rule (edge c74fa1f5587404f1d))).get 35 14 19 (by decide) (PortOrder.turn_middle (D:=edge c74fa1f5587404f1d) (E:=edge c19bb573589b7f928) (by decide) cb933c67fcf17d9eb (by decide))

theorem s108r3t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c74fa1f5587404f1d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce39c40964f09e8b4) (by decide)

theorem c2dd05b263c19e907 : Universal (edge cb26a455bec6d2c9e) 22 :=
  by_window ([ccf5d9d49ebe34753, c18e145e54d309f29] : List (Rule (edge cb26a455bec6d2c9e))).get 22 1 10 (by decide) (by decide)

theorem ce5381df46cb95042 : Universal (edge c05ec684d7ec6a1af) 22 :=
  combine_pieces c05ec684d7ec6a1af cb26a455bec6d2c9e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c2dd05b263c19e907) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c10c682e228d8febd : Rule (edge ce1ae90dac44cac4f) :=
  labelled_rule ce1ae90dac44cac4f c506505ea77394bb5 c05ec684d7ec6a1af ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce5381df46cb95042) (by decide) (by decide)

def ce429ffba141831be : Rule (edge ce1ae90dac44cac4f) :=
  labelled_rule ce1ae90dac44cac4f c8fc51f7eb37c7936 c158487cc9ef061db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 21 (by exact @c9a42a21c55c730d0) (by exact @cb43e9c01543959ae) (by decide) (by decide)

theorem c854009edccbf0eb2 : Universal (edge ce1ae90dac44cac4f) 37 :=
  ScoreSeed.by_scores ([c4379643bd3a87271, c10c682e228d8febd, ce429ffba141831be] : List (Rule (edge ce1ae90dac44cac4f))).get 37 15 20 (by decide) (PortOrder.turn_middle (D:=edge ce1ae90dac44cac4f) (E:=edge cf3fa94f03f661b7a) (by decide) c192bd78914bf46fc (by decide))

theorem s108r4t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 4 0) 37 :=
  SingleCatalog.placed _ ce1ae90dac44cac4f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c854009edccbf0eb2) (by decide)

theorem cfd325d86ca10f6e2 : Universal (edge cfc789f569e54feef) 25 :=
  combine_pieces cfc789f569e54feef c8d33bc78bad603c4 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 6 (by exact @c2fecafd673990b5c) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cecaedfb0565bdbc3 : Rule (edge ce1d5adcca912e2b0) :=
  labelled_rule ce1d5adcca912e2b0 c506505ea77394bb5 cfc789f569e54feef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cfd325d86ca10f6e2) (by decide) (by decide)

def cde9b23a3ea21fc07 : Rule (edge ce1d5adcca912e2b0) :=
  labelled_rule ce1d5adcca912e2b0 c0ac2352b3caf5ecb c158487cc9ef061db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 21 (by exact @ca55cf2462b51fe6b) (by exact @cb43e9c01543959ae) (by decide) (by decide)

theorem c9a925ad96b20cc29 : Universal (edge ce1d5adcca912e2b0) 39 :=
  ScoreSeed.by_scores ([cb3c8fcd5080e2523, cecaedfb0565bdbc3, cde9b23a3ea21fc07] : List (Rule (edge ce1d5adcca912e2b0))).get 39 16 20 (by decide) c00341dc387ee59ca

theorem s108r5t0 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 5 0) 39 :=
  SingleCatalog.placed _ ce1d5adcca912e2b0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c9a925ad96b20cc29) (by decide)

theorem c97d85aee30fdc670 : Universal (edge c396feb8c2a660e91) 17 :=
  combine_pieces c396feb8c2a660e91 c621f1b8dec3b6b66 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @c9e76f141fc8457b3) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c565db2f3133b6562 : Rule (edge caf225fedcbaef428) :=
  labelled_rule caf225fedcbaef428 c4781a4657d72e7b6 c396feb8c2a660e91 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    1 17 (by exact @cd06fbaed28e3fe49) (by exact @c97d85aee30fdc670) (by decide) (by decide)

theorem c251fe3277d2e327e : Universal (edge c3768fca6c884ba50) 18 :=
  combine_pieces c3768fca6c884ba50 ca666ebf84db14ac6 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @cbd9c66965830a3a8) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c8f3227c37add0803 : Rule (edge caf225fedcbaef428) :=
  labelled_rule caf225fedcbaef428 c506505ea77394bb5 c3768fca6c884ba50 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c251fe3277d2e327e) (by decide) (by decide)

theorem c5f80417ee3789b27 : Universal (edge caf225fedcbaef428) 31 :=
  PortOrder.by_crossing ([c565db2f3133b6562, c8f3227c37add0803] : List (Rule (edge caf225fedcbaef428))).get ([c48358937120705b8, c5792db152aa2cbd9] : List (PortOrder.Rule (edge caf225fedcbaef428))).get 31 15 (by decide) (by decide) (by decide)

theorem s108r0t1 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 0 1) 31 :=
  SingleCatalog.placed _ caf225fedcbaef428 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5f80417ee3789b27) (by decide)

theorem c3241eddb9251544c : Universal (edge c99acd17a250b275e) 18 :=
  combine_pieces c99acd17a250b275e c91d412125e110297 c39922b1b82fd3bdd ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c8dcb967d736ec01c) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c8a7bfebbe6bbe283 : Rule (edge c64db1df0cb5db23a) :=
  labelled_rule c64db1df0cb5db23a c4781a4657d72e7b6 c99acd17a250b275e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inl 0, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c3241eddb9251544c) (by decide) (by decide)

theorem cd205c99005592891 : Universal (edge c64db1df0cb5db23a) 33 :=
  PortOrder.by_crossing ([c8a7bfebbe6bbe283] : List (Rule (edge c64db1df0cb5db23a))).get ([c5b8934eef1f86440, cf1606b2b52994907, c228698a057213803] : List (PortOrder.Rule (edge c64db1df0cb5db23a))).get 33 16 (by decide) (by decide) (by decide)

theorem s108r1t1 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c64db1df0cb5db23a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cd205c99005592891) (by decide)

theorem c537928a1d47c22b7 : Universal (edge cbda8a15ca06d1bad) 20 :=
  combine_pieces cbda8a15ca06d1bad cbfc3f1bddae544a2 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @ca10385db2ab10324) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cca67008fddf6b463 : Rule (edge cff61f673b54edcc8) :=
  labelled_rule cff61f673b54edcc8 c506505ea77394bb5 cbda8a15ca06d1bad ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c537928a1d47c22b7) (by decide) (by decide)

theorem ce1f9969a6c69034e : Universal (edge cff61f673b54edcc8) 35 :=
  ScoreSeed.by_scores ([cca67008fddf6b463, cddf131b458bd374d] : List (Rule (edge cff61f673b54edcc8))).get 35 14 19 (by decide) c43ecfd69884d1bba

theorem s108r2t1 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cff61f673b54edcc8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ce1f9969a6c69034e) (by decide)

theorem c29af5465b99743c0 : Universal (edge cc4ac32fe628d946c) 21 :=
  by_window ([c28875807ba8193a4, c8345e8576de02332] : List (Rule (edge cc4ac32fe628d946c))).get 21 1 10 (by decide) (by decide)

theorem c95abfeb9677f32ce : Universal (edge c593d97952a2f95b4) 21 :=
  combine_pieces c593d97952a2f95b4 cc4ac32fe628d946c c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    21 6 (by exact @c29af5465b99743c0) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cdf924914d9e0b415 : Rule (edge c2bc6ece51c81baa3) :=
  labelled_rule c2bc6ece51c81baa3 c506505ea77394bb5 c593d97952a2f95b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c95abfeb9677f32ce) (by decide) (by decide)

theorem c6a239976c44e36b0 : Universal (edge c2bc6ece51c81baa3) 37 :=
  ScoreSeed.by_scores ([cdf924914d9e0b415, c67408e07cdd56fab] : List (Rule (edge c2bc6ece51c81baa3))).get 37 15 20 (by decide) c4df4579258f89de5

theorem s108r3t1 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c2bc6ece51c81baa3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c6a239976c44e36b0) (by decide)

def c22663d74c942e86a : Rule (edge c1215f12d7e6237c4) :=
  labelled_rule c1215f12d7e6237c4 c506505ea77394bb5 c4379218e37cd0065 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c69daa926d27d6667) (by decide) (by decide)

theorem c204a9a3a56968f11 : Universal (edge c1215f12d7e6237c4) 19 :=
  ScoreSeed.by_scores ([c57e526137b309bdf, c6bb9e747f2445d5c, c35a707400aebd80c, c22663d74c942e86a] : List (Rule (edge c1215f12d7e6237c4))).get 19 3 9 (by decide) ce0c973f1b70b07a6

theorem cfdc4568f759d8bfd : Universal (edge c84e01704f2b79507) 20 :=
  combine_pieces c84e01704f2b79507 c1215f12d7e6237c4 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 6 (by exact @c204a9a3a56968f11) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c9d0e26880955e370 : Rule (edge c3d0ab9b0c12052ea) :=
  labelled_rule c3d0ab9b0c12052ea c506505ea77394bb5 c84e01704f2b79507 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cfdc4568f759d8bfd) (by decide) (by decide)

theorem cae7df82c8fee5696 : Universal (edge c3d0ab9b0c12052ea) 35 :=
  PortOrder.by_crossing ([c9d0e26880955e370] : List (Rule (edge c3d0ab9b0c12052ea))).get ([c3a41200901ffcf34, c906eacd926582ae4] : List (PortOrder.Rule (edge c3d0ab9b0c12052ea))).get 35 17 (by decide) (by decide) (by decide)

theorem s108r1t2 : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c3d0ab9b0c12052ea (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cae7df82c8fee5696) (by decide)

theorem s108proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true r t)
    (29+2*r+2*t+s108cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cb0d6459fdaad2512) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s108cost r t)
  unfold s108cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s108r1t2 R ht
  exact s108tail r t _ (by omega) (by omega) R ht

noncomputable def s108 : SingleCatalog.Site :=
  ⟨"c16-327287859",cb0d6459fdaad2512,12,true,s108cost,0,s108cap,fun r t => by exact @s108proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

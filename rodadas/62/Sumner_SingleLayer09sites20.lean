import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x10
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x03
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

theorem c2e847ec9f8b22a54 : Universal (edge cd99272c19d8984c1) 35 :=
  ScoreSeed.by_scores ([c5519ec47d8ce4518, cc4adc40496f150f4] : List (Rule (edge cd99272c19d8984c1))).get 35 15 19 (by decide) cdb09da785925e162

theorem s36r3t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 3 0) 35 :=
  SingleCatalog.placed _ cd99272c19d8984c1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c2e847ec9f8b22a54) (by decide)

theorem s36r4t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 4 0) 37 :=
  SingleCatalog.placed _ c21e46da64288e29e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2d21b1b60b436be9) (by decide)

theorem s36r5t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 5 0) 39 :=
  SingleCatalog.placed _ c757737daa955aa8a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd2bca251f4e6ac25) (by decide)

def ca58d0fefc6b54811 : Rule (edge c6774589e04945057) :=
  labelled_rule c6774589e04945057 c93efc5e7841fa78d c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    26 0 (by exact @ce11f1602b1830e32) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6d1155334a14f925 : Universal (edge c6774589e04945057) 41 :=
  ScoreSeed.by_scores ([cbdbfb3c50703eb64, ca58d0fefc6b54811, ca62942f0dbec146c] : List (Rule (edge c6774589e04945057))).get 41 19 22 (by decide) c9e79b82350faee90

theorem s36r6t0 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 6 0) 41 :=
  SingleCatalog.placed _ c6774589e04945057 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c6d1155334a14f925) (by decide)

theorem s36r2t1 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 2 1) 35 :=
  SingleCatalog.placed _ c7157c27535ed5e62 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c8bcb6821626000a3) (by decide)

def ccfc58014dfa07712 : Rule (edge cd78fb3c3064f2916) :=
  labelled_rule cd78fb3c3064f2916 cc2b49a1b817791f8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c74eb24646237d6b1) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdf9855710b1061f3 : Universal (edge cd78fb3c3064f2916) 37 :=
  ScoreSeed.by_scores ([ccfc58014dfa07712, c71e16d16f262bc97] : List (Rule (edge cd78fb3c3064f2916))).get 37 16 20 (by decide) c350586682c377e34

theorem s36r3t1 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 3 1) 37 :=
  SingleCatalog.placed _ cd78fb3c3064f2916 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cdf9855710b1061f3) (by decide)

theorem cafef15f7d78f9b5f : Universal (edge c54948441a80470f5) 23 :=
  combine_pieces c54948441a80470f5 c131a271f6d404c95 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 8 (by exact @c1149b38888944d31) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c0638a1ab9431bada : Rule (edge c0b753d1b0ee86daf) :=
  labelled_rule c0b753d1b0ee86daf c54948441a80470f5 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    23 0 (by exact @cafef15f7d78f9b5f) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c824da4e386be0487 : Universal (edge c0b753d1b0ee86daf) 39 :=
  ScoreSeed.by_scores ([c8a7bde960672094b, c0638a1ab9431bada, c098b600bc71dfbf2] : List (Rule (edge c0b753d1b0ee86daf))).get 39 17 21 (by decide) c3e698b175ab7265b

theorem s36r4t1 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 4 1) 39 :=
  SingleCatalog.placed _ c0b753d1b0ee86daf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c824da4e386be0487) (by decide)

theorem s36r0t2 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 0 2) 33 :=
  SingleCatalog.placed _ c1b125dcf41ad76cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c0b15df24fbbce135) (by decide)

theorem s36r1t2 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 1 2) 35 :=
  SingleCatalog.placed _ c9be8f33fd60cdbfb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c0e22d3bde516d2e3) (by decide)

theorem ce4eb6c229b846128 : Universal (edge c79b99c447148cd72) 35 :=
  PortOrder.by_crossing ([c0e767234fb4e7c91] : List (Rule (edge c79b99c447148cd72))).get ([c7b1925adb001b842, c1654eabe4c7157b8] : List (PortOrder.Rule (edge c79b99c447148cd72))).get 35 17 (by decide) (by decide) (by decide)

theorem s36r0t3 : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false 0 3) 35 :=
  SingleCatalog.placed _ c79b99c447148cd72 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @ce4eb6c229b846128) (by decide)

theorem s36proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false r t)
    (29+2*r+2*t+s36cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c859c51c0fc0ba3c5) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s36cost r t)
  unfold s36cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s36r0t3 R ht
  exact s36tail r t _ (by omega) (by omega) R ht

noncomputable def s36 : SingleCatalog.Site :=
  ⟨"c16-028625261",c859c51c0fc0ba3c5,2,false,s36cost,0,s36cap,fun r t => by exact @s36proved r t⟩

theorem ce1fe9c278f235d0c : Universal (edge cccd184d235d4079b) 24 :=
  PortOrder.by_crossing ([cef2c02075278c2b7] : List (Rule (edge cccd184d235d4079b))).get ([c691fc2e451dc2a8d] : List (PortOrder.Rule (edge cccd184d235d4079b))).get 24 12 (by decide) (by decide) (by decide)

theorem ce7321b56e52a66f5 : Universal (edge c9b68136547c7ff2f) 28 :=
  ScoreSeed.by_scores ([ca98854309dc7b08f, c0998664f02ce13f1] : List (Rule (edge c9b68136547c7ff2f))).get 28 12 15 (by decide) c15a75a65ccbfa95e

theorem c001053f945e91255 : Universal (edge c5a32f91546d2b600) 17 :=
  combine_pieces c5a32f91546d2b600 c18480907fdbc23d3 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @c0b5d69b779190fb8) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def cae11af3ec2601bbd : Rule (edge cea65d2558dcf7ba4) :=
  labelled_rule cea65d2558dcf7ba4 c5a32f91546d2b600 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c001053f945e91255) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem caa96e7bbc186658d : Universal (edge cea65d2558dcf7ba4) 30 :=
  ScoreSeed.by_scores ([ce84a756a44a9b9e4, cae11af3ec2601bbd] : List (Rule (edge cea65d2558dcf7ba4))).get 30 13 16 (by decide) ca671735f1088d2c6

theorem ce3a45b4dfccf7381 : Universal (edge c5053912c1bbf2348) 32 :=
  ScoreSeed.by_scores ([ce269f254858d0039, c1b21c22952be6a6d] : List (Rule (edge c5053912c1bbf2348))).get 32 13 18 (by decide) c1b8bdc504dfac644

theorem cdcf307f90a6d78a4 : Universal (edge c9f8bb8a6ad7e0255) 34 :=
  ScoreSeed.by_scores ([c8c6b99f069bea6d3, c8d06a81a2192aecf, c17a1888800bdfb98] : List (Rule (edge c9f8bb8a6ad7e0255))).get 34 14 18 (by decide) ca1051259656532a4

theorem c4bc0551714e3f8fc : Universal (edge cac45880fc3c23984) 36 :=
  PortOrder.by_crossing ([c5d26391456d266a4, c057fe75b2d3f19d1, c49de8192596ce994] : List (Rule (edge cac45880fc3c23984))).get ([c505abf7216837046] : List (PortOrder.Rule (edge cac45880fc3c23984))).get 36 18 (by decide) (by decide) (by decide)

theorem c493fd13bd4b93156 : Universal (edge c2a9adb746aed30a8) 38 :=
  by_window ([cb1dee4e7bbab4d39, c191366288c3d19d9] : List (Rule (edge c2a9adb746aed30a8))).get 38 0 19 (by decide) (by decide)

theorem c14747137ff653525 : Universal (edge cbee1a405e117582f) 40 :=
  by_window ([c3f5a3e61d85212d5, cba1ccc60ee7a89a3] : List (Rule (edge cbee1a405e117582f))).get 40 0 19 (by decide) (by decide)

theorem c8d2ab03c2c3486d9 : Universal (edge ccb9016a822db0161) 42 :=
  by_window ([cc7ebcc8d4451b30f, cf325387ce20ed267] : List (Rule (edge ccb9016a822db0161))).get 42 0 19 (by decide) (by decide)

theorem s49pruned (j e : ℕ) (small : 12+j<22) (enough : s49coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c69b5e50dc3b6ff13) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cccd184d235d4079b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce1fe9c278f235d0c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca61e215a6fbca37d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ccb111e7ddbb51b12) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9b68136547c7ff2f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce7321b56e52a66f5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cea65d2558dcf7ba4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @caa96e7bbc186658d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5053912c1bbf2348 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ce3a45b4dfccf7381) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9f8bb8a6ad7e0255 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cdcf307f90a6d78a4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac45880fc3c23984 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c4bc0551714e3f8fc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2a9adb746aed30a8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c493fd13bd4b93156) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbee1a405e117582f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c14747137ff653525) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccb9016a822db0161 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c8d2ab03c2c3486d9) (by omega)

theorem s49tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s49coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9e7ee66bff672d8e)) (p:=12) (edge c69b5e50dc3b6ff13) {11} 3 ⟨s49labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c69b5e50dc3b6ff13) {11} (by exact @c7c06612692b008a9)
    (by omega) (by decide) (fun h => by exact @s49pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cfa6f8a9adbde8840 : Universal (edge c9a1856fd729b879d) 16 :=
  combine_pieces c9a1856fd729b879d c29522abef58e09c2 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 4 (by exact @c7a9255f4149c8879) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c101c781ada339e96 : Rule (edge c9e7ee66bff672d8e) :=
  labelled_rule c9e7ee66bff672d8e c9a1856fd729b879d c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cfa6f8a9adbde8840) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5c9c0ceddbb08f46 : Universal (edge c9e7ee66bff672d8e) 29 :=
  ScoreSeed.by_scores ([c101c781ada339e96, c27812c7cae3a37c4] : List (Rule (edge c9e7ee66bff672d8e))).get 29 13 16 (by decide) (PortOrder.turn_middle (D:=edge c9e7ee66bff672d8e) (E:=edge c888dace98e5b32ab) (by decide) c5792096efbc76a0f (by decide))

theorem s49r0t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c9e7ee66bff672d8e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c5c9c0ceddbb08f46) (by decide)

theorem c496169c3ec874fbb : Universal (edge c84f48024bb34a0b9) 18 :=
  combine_pieces c84f48024bb34a0b9 cdb6375898a05e28d caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @cb382de7ef0cd0e61) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c2e33946bb2e29a72 : Rule (edge cb8fbb2337fa36424) :=
  labelled_rule cb8fbb2337fa36424 c506505ea77394bb5 c84f48024bb34a0b9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c496169c3ec874fbb) (by decide) (by decide)

theorem cec4ce555024ccb1f : Universal (edge cb8fbb2337fa36424) 31 :=
  ScoreSeed.by_scores ([c2e33946bb2e29a72, ca63312db0ea57a97] : List (Rule (edge cb8fbb2337fa36424))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge cb8fbb2337fa36424) (E:=edge c7c3f8823b5a4dcd3) (by decide) c7e1ebeaf06c07d6c (by decide))

theorem s49r1t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cb8fbb2337fa36424 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cec4ce555024ccb1f) (by decide)

theorem c942fec1e4c997270 : Universal (edge c0160faaac903072a) 19 :=
  combine_pieces c0160faaac903072a c1dc981a3aee95fff caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c2542bfbff081a07f) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c62601f8480a90f0f : Rule (edge cc23d62a61c0cc7e1) :=
  labelled_rule cc23d62a61c0cc7e1 c506505ea77394bb5 c0160faaac903072a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c942fec1e4c997270) (by decide) (by decide)

theorem ca383a999db6695b7 : Universal (edge cc23d62a61c0cc7e1) 33 :=
  ScoreSeed.by_scores ([c62601f8480a90f0f, ca206f2ab7ed409dc] : List (Rule (edge cc23d62a61c0cc7e1))).get 33 13 18 (by decide) (PortOrder.turn_middle (D:=edge cc23d62a61c0cc7e1) (E:=edge ce8bb0c5fb8215bc7) (by decide) cafe944af5d30d55a (by decide))

theorem s49r2t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cc23d62a61c0cc7e1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ca383a999db6695b7) (by decide)

theorem c4a669572d8039aa8 : Universal (edge c5812219610566380) 20 :=
  combine_pieces c5812219610566380 c62044e340c244226 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c036914994aa2c703) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cec408b1344ba6e61 : Rule (edge ce89d9ed73d7d5a44) :=
  labelled_rule ce89d9ed73d7d5a44 c506505ea77394bb5 c5812219610566380 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c4a669572d8039aa8) (by decide) (by decide)

theorem c656b10d8b3c21377 : Universal (edge ce89d9ed73d7d5a44) 35 :=
  ScoreSeed.by_scores ([cec408b1344ba6e61, cf8a6d8729562cb74, cd1df634215d6efc1] : List (Rule (edge ce89d9ed73d7d5a44))).get 35 14 18 (by decide) (PortOrder.turn_middle (D:=edge ce89d9ed73d7d5a44) (E:=edge c215debdea611b5de) (by decide) cf156c4822330f8c6 (by decide))

theorem s49r3t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ce89d9ed73d7d5a44 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c656b10d8b3c21377) (by decide)

noncomputable def cf45a7460128825b9 : PortOrder.Rule (edge cdbe89750401a784c) :=
  PortOrder.labelled cdbe89750401a784c (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @cbd632aee78718a7f) (by exact @c7227043c9b76d235))
    c8877c1ad14314385 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cdbe89750401a784c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c4fe42e90316450ae c506505ea77394bb5) p)) (c8877c1ad14314385 e.1) (c8877c1ad14314385 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c084811e70bbf952e : Universal (edge cdbe89750401a784c) 37 :=
  PortOrder.by_crossing ([c1d61eebe3716fe0a] : List (Rule (edge cdbe89750401a784c))).get ([ce3ba6bbcfe44d83a, cf45a7460128825b9] : List (PortOrder.Rule (edge cdbe89750401a784c))).get 37 18 (by decide) (by decide) (by decide)

theorem s49r4t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cdbe89750401a784c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c084811e70bbf952e) (by decide)

theorem s49r5t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c70cad6effaeaa9de (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce96e7869a06a6030) (by decide)

theorem s49r6t0 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c3d3316b825d3e44c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c97208fce7e3f1329) (by decide)

theorem c788ba2b37f09ea52 : Universal (edge cb535b8d9230e721c) 18 :=
  combine_pieces cb535b8d9230e721c cc474fad04253c4fe caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @cec20f41c3327a7d1) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cfeecc057fa6b0394 : Rule (edge c9b82d51d1a8c1da7) :=
  labelled_rule c9b82d51d1a8c1da7 c506505ea77394bb5 cb535b8d9230e721c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c788ba2b37f09ea52) (by decide) (by decide)

theorem c17294071e312d85b : Universal (edge c9b82d51d1a8c1da7) 31 :=
  ScoreSeed.by_scores ([cfeecc057fa6b0394, cb3a2f4f9deecc84b] : List (Rule (edge c9b82d51d1a8c1da7))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge c9b82d51d1a8c1da7) (E:=edge cda4a1a7fb772b377) (by decide) ccd617f2b783ae3d8 (by decide))

theorem s49r0t1 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c9b82d51d1a8c1da7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c17294071e312d85b) (by decide)

theorem c7ac7d3d330bba3d8 : Universal (edge c255b5dbb99346542) 17 :=
  by_window ([c66e9401054159c68, c9dcefc1514b15941] : List (Rule (edge c255b5dbb99346542))).get 17 0 8 (by decide) (by decide)

theorem c972ee5bd847e9ad8 : Universal (edge ca25d4a285541d32b) 19 :=
  combine_pieces ca25d4a285541d32b c255b5dbb99346542 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    17 6 (by exact @c7ac7d3d330bba3d8) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ccb2b616b72ba86be : Rule (edge ccaa936130dfa6e9b) :=
  labelled_rule ccaa936130dfa6e9b c506505ea77394bb5 ca25d4a285541d32b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c972ee5bd847e9ad8) (by decide) (by decide)

theorem cd37e9a7896810a6f : Universal (edge ccaa936130dfa6e9b) 33 :=
  ScoreSeed.by_scores ([ccb2b616b72ba86be, c2e1c07566e5cec3b] : List (Rule (edge ccaa936130dfa6e9b))).get 33 13 18 (by decide) c7375d93a56607d64

theorem s49r1t1 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 1 1) 33 :=
  SingleCatalog.placed _ ccaa936130dfa6e9b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cd37e9a7896810a6f) (by decide)

theorem c7c8be46622265e24 : Universal (edge c4a4069dd9142a24c) 19 :=
  by_window ([c4a86b37954ccac4f, c8dbec60f7232e290, c90ba040ac1522cd1] : List (Rule (edge c4a4069dd9142a24c))).get 19 0 8 (by decide) (by decide)

theorem cc7224a09eaaa19b8 : Universal (edge c6b34b2f3d21267c8) 20 :=
  combine_pieces c6b34b2f3d21267c8 c4a4069dd9142a24c caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 6 (by exact @c7c8be46622265e24) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c363ae601d585fec9 : Rule (edge c27e9ffcee3ec83e5) :=
  labelled_rule c27e9ffcee3ec83e5 c506505ea77394bb5 c6b34b2f3d21267c8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cc7224a09eaaa19b8) (by decide) (by decide)

theorem c832a445f2118fe30 : Universal (edge c27e9ffcee3ec83e5) 35 :=
  ScoreSeed.by_scores ([c363ae601d585fec9, c7b1006a07e239030, c4e075bdc447c2686] : List (Rule (edge c27e9ffcee3ec83e5))).get 35 14 18 (by decide) c6b58303018504782

theorem s49r2t1 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c27e9ffcee3ec83e5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c832a445f2118fe30) (by decide)

noncomputable def c8b27264e5a07f925 : PortOrder.Rule (edge ca9849b6c675df3e1) :=
  PortOrder.labelled ca9849b6c675df3e1 (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @c0f64ac4b6b143387) (by exact @c7227043c9b76d235))
    c8877c1ad14314385 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca9849b6c675df3e1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c92d8f92f6ae621e3 c506505ea77394bb5) p)) (c8877c1ad14314385 e.1) (c8877c1ad14314385 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4a5630ca12947e66 : Universal (edge ca9849b6c675df3e1) 37 :=
  PortOrder.by_crossing ([c6ee6077b9f50288a] : List (Rule (edge ca9849b6c675df3e1))).get ([c8d83b1e123dc55a1, c8b27264e5a07f925] : List (PortOrder.Rule (edge ca9849b6c675df3e1))).get 37 18 (by decide) (by decide) (by decide)

theorem s49r3t1 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 3 1) 37 :=
  SingleCatalog.placed _ ca9849b6c675df3e1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c4a5630ca12947e66) (by decide)

theorem s49r4t1 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c45e948a770c1d2f0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c154d47f275378f5d) (by decide)

theorem c0d13a92ad3d80323 : Universal (edge cf4a8aad31c01c5e7) 19 :=
  combine_pieces cf4a8aad31c01c5e7 c9bbb3bd48418958c caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c9fb9e774e4d4a84e) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c7acd8242fe034660 : Rule (edge cff68caf4e578af57) :=
  labelled_rule cff68caf4e578af57 c506505ea77394bb5 cf4a8aad31c01c5e7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c0d13a92ad3d80323) (by decide) (by decide)

theorem cab1e65983fa67ccb : Universal (edge cff68caf4e578af57) 33 :=
  ScoreSeed.by_scores ([c7acd8242fe034660, cbe999da5446d0ec5] : List (Rule (edge cff68caf4e578af57))).get 33 13 18 (by decide) c1c64c0437fe0f5c7

theorem s49r0t2 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 0 2) 33 :=
  SingleCatalog.placed _ cff68caf4e578af57 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cab1e65983fa67ccb) (by decide)

theorem c268c52fad30fa0c2 : Universal (edge c31a2669e671cc6a8) 20 :=
  combine_pieces c31a2669e671cc6a8 c18ea845f7d8ce271 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c9b7d9578a7f10917) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c82b39cce1edec9e7 : Rule (edge cf8485021d3b5a168) :=
  labelled_rule cf8485021d3b5a168 c506505ea77394bb5 c31a2669e671cc6a8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c268c52fad30fa0c2) (by decide) (by decide)

theorem c8c1a6c75cd0d2499 : Universal (edge cf8485021d3b5a168) 35 :=
  ScoreSeed.by_scores ([c82b39cce1edec9e7, cb4fbf32d8667ecdd, c22f5a734915c3451] : List (Rule (edge cf8485021d3b5a168))).get 35 14 18 (by decide) ccc54d199c97361d8

theorem s49r1t2 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 1 2) 35 :=
  SingleCatalog.placed _ cf8485021d3b5a168 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c8c1a6c75cd0d2499) (by decide)

noncomputable def ca7577f0b995667b0 : PortOrder.Rule (edge c5448a728d3906c38) :=
  PortOrder.labelled c5448a728d3906c38 (PortOrder.four 4 0 14 0) (PortOrder.four 4 0 17 0) (PortOrder.four 18 0 17 0)
    (PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5) (PortOrder.four_bounds c383e005e8275dc53 c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5 (by exact @cf0dde4db00570c81) (by exact @c7227043c9b76d235) (by exact @cfe15274fec0336ac) (by exact @c7227043c9b76d235))
    c8877c1ad14314385 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5448a728d3906c38.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c383e005e8275dc53 c506505ea77394bb5 c9f8188f5f466ae36 c506505ea77394bb5) p)) (c8877c1ad14314385 e.1) (c8877c1ad14314385 e.2)))=true by decide) e he))
    [(false,true), (true,false), (false,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4fbbae93e8d424ab : Universal (edge c5448a728d3906c38) 37 :=
  PortOrder.by_crossing ([c299de8de1bba6a9b] : List (Rule (edge c5448a728d3906c38))).get ([c64a2308af900e82d, ca7577f0b995667b0] : List (PortOrder.Rule (edge c5448a728d3906c38))).get 37 18 (by decide) (by decide) (by decide)

theorem s49r2t2 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c5448a728d3906c38 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c4fbbae93e8d424ab) (by decide)

theorem cd559f328160789e9 : Universal (edge c979ae1bbb0f6b858) 20 :=
  combine_pieces c979ae1bbb0f6b858 cd0eec0b956fd8efd caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cb1634b8904c6cc4b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c016ed656e74659c4 : Rule (edge c4b2aded8ef9f8902) :=
  labelled_rule c4b2aded8ef9f8902 c506505ea77394bb5 c979ae1bbb0f6b858 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd559f328160789e9) (by decide) (by decide)

theorem cb1e83c09cb729e45 : Universal (edge c4b2aded8ef9f8902) 35 :=
  ScoreSeed.by_scores ([c016ed656e74659c4, cf8c9b6cd424aebb0, cb35a43b76d4fe057] : List (Rule (edge c4b2aded8ef9f8902))).get 35 14 18 (by decide) cffcd4787a6f46503

theorem s49r0t3 : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c4b2aded8ef9f8902 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cb1e83c09cb729e45) (by decide)

theorem s49proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true r t)
    (29+2*r+2*t+s49cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9e7ee66bff672d8e) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s49cost r t)
  unfold s49cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s49r0t3 R ht
  exact s49tail r t _ (by omega) (by omega) R ht

noncomputable def s49 : SingleCatalog.Site :=
  ⟨"c16-125423998",c9e7ee66bff672d8e,12,true,s49cost,0,s49cap,fun r t => by exact @s49proved r t⟩

theorem c4af3039765decadb : Universal (edge c3fb6a5fad91d3a9d) 26 :=
  by_window ([cdaaea1ccfec7fd63, cfbc8981fb789e592] : List (Rule (edge c3fb6a5fad91d3a9d))).get 26 0 9 (by decide) (by decide)

theorem c0cf24f0389f9de02 : Universal (edge c2f67719b800698d0) 28 :=
  by_window ([c13f60ef6ac2edaa0, c9b992dfc69825215] : List (Rule (edge c2f67719b800698d0))).get 28 0 11 (by decide) (by decide)

theorem c6e60a412ccc6ba8b : Universal (edge ce2d80bf951d28acd) 30 :=
  by_window ([c94f11be24523d868, c3f379b500b143c61] : List (Rule (edge ce2d80bf951d28acd))).get 30 0 13 (by decide) (by decide)

theorem c43cf8add12245c26 : Universal (edge cb02f329a312f80cd) 32 :=
  by_window ([c05337da9e506683f, c21e597536ab14f8c] : List (Rule (edge cb02f329a312f80cd))).get 32 0 13 (by decide) (by decide)

theorem cf723d5aacb9015a8 : Universal (edge c3866fb14bb56fcd1) 34 :=
  by_window ([c910d3184dfcc05f2, c7bff63debfbe0246] : List (Rule (edge c3866fb14bb56fcd1))).get 34 0 13 (by decide) (by decide)

theorem s50pruned (j e : ℕ) (small : 12+j<18) (enough : s50coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0b117ba11e5a5df7) {9} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdbad7964d0951daf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6fed1aefa2f2d01f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3fb6a5fad91d3a9d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4af3039765decadb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2f67719b800698d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c0cf24f0389f9de02) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce2d80bf951d28acd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c6e60a412ccc6ba8b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb02f329a312f80cd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c43cf8add12245c26) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3866fb14bb56fcd1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cf723d5aacb9015a8) (by omega)

theorem s50tail (r t e : ℕ) (degree : 3≤r+2*t+e) (core : s50coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c48fcb5cbdbc8db48)) (p:=10) (edge c0b117ba11e5a5df7) {9} 3 ⟨s50labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=18) (a:=3+r) (extra:=e) (edge c0b117ba11e5a5df7) {9} (by exact @c5540cd6859ea694b)
    (by omega) (by decide) (fun h => by exact @s50pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({9} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cff05b833b31fee07 : Universal (edge c7fb37e8086f254e6) 20 :=
  by_window ([cab353bc9f3fcfed5, cdd1549432abe7153, c24159dad641f3394] : List (Rule (edge c7fb37e8086f254e6))).get 20 0 9 (by decide) (by decide)

def cd24ca4025612e613 : Rule (edge c8bcea64d9e92a8eb) :=
  labelled_rule c8bcea64d9e92a8eb c506505ea77394bb5 c7fb37e8086f254e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cff05b833b31fee07) (by decide) (by decide)

theorem c7e16950894a5b90b : Universal (edge c8bcea64d9e92a8eb) 22 :=
  by_window ([cccc6c125f8411e7c, c72b36641e113bee4, cd24ca4025612e613, cd1d2763e27db1777] : List (Rule (edge c8bcea64d9e92a8eb))).get 22 0 11 (by decide) (by decide)

def c307e9e2c81a21036 : Rule (edge c48fcb5cbdbc8db48) :=
  labelled_rule c48fcb5cbdbc8db48 c506505ea77394bb5 c8bcea64d9e92a8eb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7e16950894a5b90b) (by decide) (by decide)

theorem c74b770d631b3e665 : Universal (edge c48fcb5cbdbc8db48) 29 :=
  by_window ([ca5d969915d96837d, c307e9e2c81a21036] : List (Rule (edge c48fcb5cbdbc8db48))).get 29 0 13 (by decide) (by decide)

theorem s50r0t0 : Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true 0 0) 29 :=
  SingleCatalog.placed _ c48fcb5cbdbc8db48 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c74b770d631b3e665) (by decide)

theorem c1d0dd17cc7111e13 : Universal (edge c2c146a300e630ae4) 22 :=
  LeafCertificates.relabel c2c146a300e630ae4 c8bcea64d9e92a8eb ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 12]).get false (by decide) (by decide) (by exact @c7e16950894a5b90b) (by decide)

def ccc3be9ff0700277c : Rule (edge cb2a2ca130f544ec8) :=
  labelled_rule cb2a2ca130f544ec8 c506505ea77394bb5 c2c146a300e630ae4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1d0dd17cc7111e13) (by decide) (by decide)

theorem c6bf6117035eab584 : Universal (edge cb2a2ca130f544ec8) 26 :=
  by_window ([c9abc826da036c264, ccc3be9ff0700277c, c2aacba089970b960] : List (Rule (edge cb2a2ca130f544ec8))).get 26 0 13 (by decide) (by decide)

def c82087fe0e2c98d13 : Rule (edge c4730f61af091ed0d) :=
  labelled_rule c4730f61af091ed0d c506505ea77394bb5 cb2a2ca130f544ec8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c6bf6117035eab584) (by decide) (by decide)

theorem ccd5377ec1b626113 : Universal (edge c4730f61af091ed0d) 31 :=
  by_window ([cc494d6913e8fc33f, c82087fe0e2c98d13] : List (Rule (edge c4730f61af091ed0d))).get 31 0 15 (by decide) (by decide)

theorem s50r1t0 : Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true 1 0) 31 :=
  SingleCatalog.placed _ c4730f61af091ed0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ccd5377ec1b626113) (by decide)

def cd16b7c8bde005956 : Rule (edge c7f48d7b81c67ea34) :=
  labelled_rule c7f48d7b81c67ea34 c506505ea77394bb5 cb7d79537a71dd113 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c4ea4d45ee2d15463) (by decide) (by decide)

theorem c58e7dc7109cb7d1f : Universal (edge c7f48d7b81c67ea34) 28 :=
  by_window ([cd05993fdebc0d935, c64869bca95023393, cd16b7c8bde005956] : List (Rule (edge c7f48d7b81c67ea34))).get 28 0 12 (by decide) (by decide)

def cfe1b2e875b0ccd9a : Rule (edge c6891465e8a64ded2) :=
  labelled_rule c6891465e8a64ded2 c506505ea77394bb5 c7f48d7b81c67ea34 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c58e7dc7109cb7d1f) (by decide) (by decide)

theorem cf2c3774a88ddaee0 : Universal (edge c6891465e8a64ded2) 33 :=
  by_window ([c52df615909468566, cfe1b2e875b0ccd9a, c2186a6e27a3965d7] : List (Rule (edge c6891465e8a64ded2))).get 33 0 13 (by decide) (by decide)

theorem s50r2t0 : Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c6891465e8a64ded2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cf2c3774a88ddaee0) (by decide)

theorem c1c9dd33424cc4316 : Universal (edge c427f2b3e2d95b0e8) 31 :=
  by_window ([c25de811e226e0af2, c7c48e13e26d6b8e5, c6578eccc4701730e] : List (Rule (edge c427f2b3e2d95b0e8))).get 31 3 13 (by decide) (by decide)

theorem s50r0t1 : Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true 0 1) 31 :=
  SingleCatalog.placed _ c427f2b3e2d95b0e8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c1c9dd33424cc4316) (by decide)

theorem s50proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true r t)
    (29+2*r+2*t+s50cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c48fcb5cbdbc8db48) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s50cost r t)
  unfold s50cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s50r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s50r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s50r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s50r0t1 R ht
  exact s50tail r t _ (by omega) (by omega) R ht

noncomputable def s50 : SingleCatalog.Site :=
  ⟨"c16-131296762",c48fcb5cbdbc8db48,10,true,s50cost,0,s50cap,fun r t => by exact @s50proved r t⟩

theorem c19fe48092d7e7376 : Universal (edge c80e87acb9c469893) 20 :=
  by_window ([cae7b5f822b1b316b, c4ef34cf8678ae19f] : List (Rule (edge c80e87acb9c469893))).get 20 0 10 (by decide) (by decide)

def c7976f0b2c074a2bb : Rule (edge c122b479d8ee6e92a) :=
  labelled_rule c122b479d8ee6e92a c506505ea77394bb5 c9f7c3f5db2db3640 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cc0f35bbb22049b17) (by decide) (by decide)

theorem c3152a6f73423d95e : Universal (edge c122b479d8ee6e92a) 24 :=
  by_window ([c7976f0b2c074a2bb, c0fe048135544d01f] : List (Rule (edge c122b479d8ee6e92a))).get 24 0 11 (by decide) (by decide)

def cb4b7da069b1c2f0f : Rule (edge c439c7a133549484c) :=
  labelled_rule c439c7a133549484c c506505ea77394bb5 c835df8c07995bd53 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c56b71e38c84dc276) (by decide) (by decide)

theorem c86055df1a4a789bf : Universal (edge c439c7a133549484c) 28 :=
  ScoreSeed.by_scores ([cb4b7da069b1c2f0f, c2d828f9a5407b835] : List (Rule (edge c439c7a133549484c))).get 28 12 15 (by decide) c7ba35918cfc06c4a

def c12684360feca7e9e : Rule (edge caa45bc3deaa9d8f5) :=
  labelled_rule caa45bc3deaa9d8f5 c506505ea77394bb5 c4515c9fa60585d4d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c9553c12924ff6ce4) (by decide) (by decide)

theorem ca843967a98f735e8 : Universal (edge caa45bc3deaa9d8f5) 30 :=
  ScoreSeed.by_scores ([c9d49daddc76374c1, c12684360feca7e9e] : List (Rule (edge caa45bc3deaa9d8f5))).get 30 13 17 (by decide) cca1c132ca182b917

theorem c44f952ed7fd80711 : Universal (edge c80173960b56b5777) 20 :=
  combine_pieces c80173960b56b5777 c80e87acb9c469893 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @c19fe48092d7e7376) (by exact @cc08c759421f57f75) (by decide) (by decide)

def ce9c21638fc330e0f : Rule (edge c4c38217280076c3d) :=
  labelled_rule c4c38217280076c3d c506505ea77394bb5 c80173960b56b5777 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c44f952ed7fd80711) (by decide) (by decide)

theorem c0c6faf4fed777694 : Universal (edge c4c38217280076c3d) 32 :=
  ScoreSeed.by_scores ([cdedd3c1806dbb904, ce9c21638fc330e0f] : List (Rule (edge c4c38217280076c3d))).get 32 14 19 (by decide) c6b48b35fd1a8308a

noncomputable def c5c444ed0f84fc0a9 : PortOrder.Rule (edge c383ebf5b1303bd1f) :=
  PortOrder.labelled c383ebf5b1303bd1f (PortOrder.four 0 5 11 0) (PortOrder.four 0 5 16 0) (PortOrder.four 0 16 16 0)
    (PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ce3bb414ec0b095d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c23c160a343dda29e ce3bb414ec0b095d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3eac7d81e22cfc6b) (by exact @ca18b6039a37ef18e) (by exact @c7227043c9b76d235))
    c921f7011f0597a88 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c383ebf5b1303bd1f.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c23c160a343dda29e ce3bb414ec0b095d6 c506505ea77394bb5) p)) (c921f7011f0597a88 e.1) (c921f7011f0597a88 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cdcd305f17293a3cf : Universal (edge c383ebf5b1303bd1f) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c383ebf5b1303bd1f))).get ([c5c444ed0f84fc0a9] : List (PortOrder.Rule (edge c383ebf5b1303bd1f))).get 34 17 (by decide) (by decide) (by decide)

noncomputable def c782b7205142f8f38 : PortOrder.Rule (edge c7de57f774a9c7ad1) :=
  PortOrder.labelled c7de57f774a9c7ad1 (PortOrder.four 0 6 11 0) (PortOrder.four 0 6 16 0) (PortOrder.four 0 17 16 0)
    (PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce3bb414ec0b095d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c610b7f39ce6e06a1 ce3bb414ec0b095d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c3ce7e2d578d5b7e1) (by exact @ca18b6039a37ef18e) (by exact @c7227043c9b76d235))
    c26ea5746053399b7 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c7de57f774a9c7ad1.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c610b7f39ce6e06a1 ce3bb414ec0b095d6 c506505ea77394bb5) p)) (c26ea5746053399b7 e.1) (c26ea5746053399b7 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7cb9ab2b1996044d : Universal (edge c7de57f774a9c7ad1) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7de57f774a9c7ad1))).get ([c782b7205142f8f38] : List (PortOrder.Rule (edge c7de57f774a9c7ad1))).get 36 18 (by decide) (by decide) (by decide)

noncomputable def cc18300f6da899753 : PortOrder.Rule (edge c4728521579c5cc59) :=
  PortOrder.labelled c4728521579c5cc59 (PortOrder.four 0 7 11 0) (PortOrder.four 0 7 16 0) (PortOrder.four 0 18 16 0)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce3bb414ec0b095d6 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 ce3bb414ec0b095d6 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @ca18b6039a37ef18e) (by exact @c7227043c9b76d235))
    c013bd0afa2ca97d9 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c4728521579c5cc59.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 ce3bb414ec0b095d6 c506505ea77394bb5) p)) (c013bd0afa2ca97d9 e.1) (c013bd0afa2ca97d9 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cf474f075afe1f99d : Universal (edge c4728521579c5cc59) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4728521579c5cc59))).get ([cc18300f6da899753] : List (PortOrder.Rule (edge c4728521579c5cc59))).get 38 19 (by decide) (by decide) (by decide)

theorem s75pruned (j e : ℕ) (small : 12+j<20) (enough : s75coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c80e87acb9c469893) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c122b479d8ee6e92a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c3152a6f73423d95e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c581813159acbbb07 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ca04bfed2de10e830) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c439c7a133549484c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c86055df1a4a789bf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caa45bc3deaa9d8f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @ca843967a98f735e8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4c38217280076c3d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c0c6faf4fed777694) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c383ebf5b1303bd1f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cdcd305f17293a3cf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7de57f774a9c7ad1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c7cb9ab2b1996044d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4728521579c5cc59 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cf474f075afe1f99d) (by omega)

theorem s75tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s75coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ce016328bf1139947)) (p:=12) (edge c80e87acb9c469893) {11} 3 ⟨s75labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c80e87acb9c469893) {11} (by exact @c19fe48092d7e7376)
    (by omega) (by decide) (fun h => by exact @s75pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def ca9703285d7bf47d1 : Rule (edge ce016328bf1139947) :=
  labelled_rule ce016328bf1139947 c506505ea77394bb5 c4d9da96da7b14556 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cc821a8a39471cb24) (by decide) (by decide)

theorem ccbecb1241419db92 : Universal (edge ce016328bf1139947) 29 :=
  ScoreSeed.by_scores ([ca9703285d7bf47d1, c8783bb3bd033bf3f] : List (Rule (edge ce016328bf1139947))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge ce016328bf1139947) (E:=edge c83dda208c2ea12cd) (by decide) c5f1ef684d85ef8be (by decide))

theorem s75r0t0 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 0 0) 29 :=
  SingleCatalog.placed _ ce016328bf1139947 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ccbecb1241419db92) (by decide)

def c1ae4ff0064265ce0 : Rule (edge c974c34226b396ef6) :=
  labelled_rule c974c34226b396ef6 c506505ea77394bb5 c71aaeb726528c8a1 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce9718c55c7f0c944) (by decide) (by decide)

theorem c99c2bec982884d5e : Universal (edge c974c34226b396ef6) 31 :=
  ScoreSeed.by_scores ([cf02952478d2bb092, c1ae4ff0064265ce0] : List (Rule (edge c974c34226b396ef6))).get 31 13 18 (by decide) (PortOrder.turn_middle (D:=edge c974c34226b396ef6) (E:=edge cee014edfabd57a8f) (by decide) c1d0bf7eda85c3d60 (by decide))

theorem s75r1t0 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c974c34226b396ef6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c99c2bec982884d5e) (by decide)

def cc717535376e1e9ce : Rule (edge c7576269e9ac89f6a) :=
  labelled_rule c7576269e9ac89f6a c506505ea77394bb5 c10a3ce83bdd044aa ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c0ae1985331ce6ab8) (by decide) (by decide)

def c05fcdcf759833558 : Rule (edge c7576269e9ac89f6a) :=
  labelled_rule c7576269e9ac89f6a c23c160a343dda29e c80e87acb9c469893 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c19fe48092d7e7376) (by decide) (by decide)

theorem c74f492a49e8569a4 : Universal (edge c7576269e9ac89f6a) 33 :=
  ScoreSeed.by_scores ([c8aba95df9d12eec6, cc717535376e1e9ce, c05fcdcf759833558] : List (Rule (edge c7576269e9ac89f6a))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c7576269e9ac89f6a) (E:=edge c9db679fbb944a57d) (by decide) c5b49dc2208632103 (by decide))

theorem s75r2t0 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c7576269e9ac89f6a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c74f492a49e8569a4) (by decide)

def c5a209414885d707b : Rule (edge c3612b7712e87636c) :=
  labelled_rule c3612b7712e87636c c506505ea77394bb5 c5a40cd72d9130194 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c9785ae6f9aa5afdf) (by decide) (by decide)

def ce482c9ae6ba6eef4 : Rule (edge c3612b7712e87636c) :=
  labelled_rule c3612b7712e87636c c610b7f39ce6e06a1 c80e87acb9c469893 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c19fe48092d7e7376) (by decide) (by decide)

theorem c7a60108bd7d85729 : Universal (edge c3612b7712e87636c) 35 :=
  ScoreSeed.by_scores ([c436ef102c13c7516, c5a209414885d707b, ce482c9ae6ba6eef4] : List (Rule (edge c3612b7712e87636c))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c3612b7712e87636c) (E:=edge c9de2189484edb442) (by decide) cb60a8acdf366e803 (by decide))

theorem s75r3t0 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c3612b7712e87636c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c7a60108bd7d85729) (by decide)

def c9f9e65877294c7bc : Rule (edge cfbd7d0237399921d) :=
  labelled_rule cfbd7d0237399921d c98c18cf626a1ceba c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c837567910d46b129) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c38112fb160a9f225 : Rule (edge cfbd7d0237399921d) :=
  labelled_rule cfbd7d0237399921d c506505ea77394bb5 cffef4d1ca96a6139 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c8db96fef4547143d) (by decide) (by decide)

def c9cc689582566eba8 : Rule (edge cfbd7d0237399921d) :=
  labelled_rule cfbd7d0237399921d c8fc51f7eb37c7936 c80e87acb9c469893 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @c19fe48092d7e7376) (by decide) (by decide)

theorem c033c9f9c3986480c : Universal (edge cfbd7d0237399921d) 37 :=
  ScoreSeed.by_scores ([c9f9e65877294c7bc, c38112fb160a9f225, c9cc689582566eba8] : List (Rule (edge cfbd7d0237399921d))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge cfbd7d0237399921d) (E:=edge c7f4bee92eaf7ee3e) (by decide) c32df15e44851a6dd (by decide))

theorem s75r4t0 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cfbd7d0237399921d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c033c9f9c3986480c) (by decide)

def cfd200beb3fe265d8 : Rule (edge c29fc91b603245672) :=
  labelled_rule c29fc91b603245672 c506505ea77394bb5 c54244ea22da22bbb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cd35f822f2a6192ab) (by decide) (by decide)

theorem c8e3505eecc33c351 : Universal (edge c29fc91b603245672) 31 :=
  ScoreSeed.by_scores ([cff471cffcdc48bf5, cfd200beb3fe265d8] : List (Rule (edge c29fc91b603245672))).get 31 13 18 (by decide) c037c17261392e2ab

theorem s75r0t1 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c29fc91b603245672 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c8e3505eecc33c351) (by decide)

def c2fb4dddff4c14dc5 : Rule (edge cd405e84df77665fb) :=
  labelled_rule cd405e84df77665fb c506505ea77394bb5 c3321f96b89340f7b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c31e0007cb53299fa) (by decide) (by decide)

theorem ca0df65ef18919f4d : Universal (edge cfc20f30467aefac1) 20 :=
  combine_pieces cfc20f30467aefac1 c80e87acb9c469893 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c19fe48092d7e7376) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c5fa8015001473ca1 : Rule (edge cd405e84df77665fb) :=
  labelled_rule cd405e84df77665fb c4038fb9b25c265fd cfc20f30467aefac1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @ca0df65ef18919f4d) (by decide) (by decide)

theorem cf4d54b25a16f7bfe : Universal (edge cd405e84df77665fb) 33 :=
  ScoreSeed.by_scores ([c8ee39690a3076592, c2fb4dddff4c14dc5, c5fa8015001473ca1] : List (Rule (edge cd405e84df77665fb))).get 33 14 19 (by decide) c5ab46d39df439212

theorem s75r1t1 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cd405e84df77665fb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf4d54b25a16f7bfe) (by decide)

def ce050eba88cc3d22c : Rule (edge cc3e6dcb408ba82e7) :=
  labelled_rule cc3e6dcb408ba82e7 c506505ea77394bb5 c55ab7a1c4554cfe0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cf653677a625cc764) (by decide) (by decide)

def c8df72e57894d204b : Rule (edge cc3e6dcb408ba82e7) :=
  labelled_rule cc3e6dcb408ba82e7 c23c160a343dda29e cfc20f30467aefac1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @ca0df65ef18919f4d) (by decide) (by decide)

theorem c59b8d850aa29e629 : Universal (edge cc3e6dcb408ba82e7) 35 :=
  ScoreSeed.by_scores ([ccc16320b4c901345, ce050eba88cc3d22c, c8df72e57894d204b] : List (Rule (edge cc3e6dcb408ba82e7))).get 35 15 19 (by decide) ca36d592a3ae4a520

theorem s75r2t1 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cc3e6dcb408ba82e7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c59b8d850aa29e629) (by decide)

def cc6e6a5d4fb5de047 : Rule (edge c7fc28466986c7db7) :=
  labelled_rule c7fc28466986c7db7 c506505ea77394bb5 ce587453ec2a1fa73 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c6a3ac6ac142c78a0) (by decide) (by decide)

theorem c6e1a542636eca25f : Universal (edge c52df7014dda485e2) 20 :=
  combine_pieces c52df7014dda485e2 c80e87acb9c469893 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c19fe48092d7e7376) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1e2ce2eca7e559aa : Rule (edge c7fc28466986c7db7) :=
  labelled_rule c7fc28466986c7db7 c333a878e83ea8d96 c52df7014dda485e2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c6e1a542636eca25f) (by decide) (by decide)

theorem c2ee3a84a45c08b2b : Universal (edge c7fc28466986c7db7) 33 :=
  ScoreSeed.by_scores ([cd38afe93faf8b071, cc6e6a5d4fb5de047, c1e2ce2eca7e559aa] : List (Rule (edge c7fc28466986c7db7))).get 33 14 19 (by decide) c34546e59a87e5d7f

theorem s75r0t2 : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c7fc28466986c7db7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c2ee3a84a45c08b2b) (by decide)

theorem s75proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce016328bf1139947) 12 true r t)
    (29+2*r+2*t+s75cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce016328bf1139947) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s75cost r t)
  unfold s75cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s75r0t2 R ht
  exact s75tail r t _ (by omega) (by omega) R ht

noncomputable def s75 : SingleCatalog.Site :=
  ⟨"c16-214539684",ce016328bf1139947,12,true,s75cost,0,s75cap,fun r t => by exact @s75proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

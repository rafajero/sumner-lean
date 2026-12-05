import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x08
import Sumner_SingleLayer05x03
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

theorem s55tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s55coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cc6c7b748e81f161b)) (p:=12) (edge c70e251a014d3980c) {0} 3 ⟨s55labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c70e251a014d3980c) {0} (by exact @c42b937ce2f4e68c8)
    (by omega) (by decide) (fun h => by exact @s55pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c83134090e767727a : Universal (edge ce02f921c6c82ac4c) 24 :=
  combine_pieces ce02f921c6c82ac4c c52df0cc243f9c8e9 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @c274945871e4aacb3) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c30503604c134222d : Rule (edge c0e8ea13dc16b9119) :=
  labelled_rule c0e8ea13dc16b9119 c506505ea77394bb5 ce02f921c6c82ac4c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c83134090e767727a) (by decide) (by decide)

theorem c05794ad626413a65 : Universal (edge c0e8ea13dc16b9119) 33 :=
  ScoreSeed.by_scores ([c09a64f1048873464, c30503604c134222d, c249b7e12f89694a0] : List (Rule (edge c0e8ea13dc16b9119))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c0e8ea13dc16b9119) (E:=edge c268832d82e497c36) (by decide) caf0e4b134914277c (by decide))

theorem s55r2t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c0e8ea13dc16b9119 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c05794ad626413a65) (by decide)

theorem c4c50545940e9bc51 : Universal (edge c3832398b285416e8) 26 :=
  combine_pieces c3832398b285416e8 cf62390cb1ae247fb ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 4 (by exact @c8b6ef964866170ee) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c6ea955eca82792b7 : Rule (edge c34a2f0290f9c014c) :=
  labelled_rule c34a2f0290f9c014c c506505ea77394bb5 c3832398b285416e8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c4c50545940e9bc51) (by decide) (by decide)

theorem ce414b09111b9f6e2 : Universal (edge c34a2f0290f9c014c) 35 :=
  ScoreSeed.by_scores ([c4cf84e2253b533b5, c6ea955eca82792b7, c0c6065517afe74e1] : List (Rule (edge c34a2f0290f9c014c))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c34a2f0290f9c014c) (E:=edge c208796a9a5f956cb) (by decide) ceb8286eaf5332b54 (by decide))

theorem s55r3t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c34a2f0290f9c014c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce414b09111b9f6e2) (by decide)

def c8616fc90934fb59a : Rule (edge c1ff27f506987da73) :=
  labelled_rule c1ff27f506987da73 c506505ea77394bb5 c162d567fab635a47 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cd418eeb55521b869) (by decide) (by decide)

theorem ce30ac0ef28fd371c : Universal (edge c1ff27f506987da73) 28 :=
  by_window ([c8616fc90934fb59a, c50103969fa075a57] : List (Rule (edge c1ff27f506987da73))).get 28 0 14 (by decide) (by decide)

theorem c7c5d920c49c26d28 : Universal (edge c766822b1c2ccd1fd) 28 :=
  combine_pieces c766822b1c2ccd1fd c1ff27f506987da73 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 4 (by exact @ce30ac0ef28fd371c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c8c4df12dc2a9bcc5 : Rule (edge c0dd67cbdbc1c0728) :=
  labelled_rule c0dd67cbdbc1c0728 c506505ea77394bb5 c766822b1c2ccd1fd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c7c5d920c49c26d28) (by decide) (by decide)

theorem c0d3bfcc83930beb4 : Universal (edge c0dd67cbdbc1c0728) 37 :=
  ScoreSeed.by_scores ([cd4a8d1dcf07fc97b, c8c4df12dc2a9bcc5, c689f602149158c20] : List (Rule (edge c0dd67cbdbc1c0728))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c0dd67cbdbc1c0728) (E:=edge cc24fa6e7a149fa55) (by decide) cfa07ef14eff7745b (by decide))

theorem s55r4t0 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c0dd67cbdbc1c0728 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0d3bfcc83930beb4) (by decide)

theorem c1caa4662ed013d1f : Universal (edge c4cde94291d709e18) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4cde94291d709e18))).get ([cb982c4b0544df7ae, c2a7c4a515889eeae, cc62a9671b572baa9] : List (PortOrder.Rule (edge c4cde94291d709e18))).get 39 19 (by decide) (by decide) (by decide)

theorem s55r4t1 : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c4cde94291d709e18 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c1caa4662ed013d1f) (by decide)

theorem s55proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true r t)
    (29+2*r+2*t+s55cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cc6c7b748e81f161b) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s55cost r t)
  unfold s55cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s55r0t3 R ht
  exact s55tail r t _ (by omega) (by omega) R ht

noncomputable def s55 : SingleCatalog.Site :=
  ⟨"c16-133620806",cc6c7b748e81f161b,12,true,s55cost,1,s55cap,fun r t => by exact @s55proved r t⟩

theorem cd1990e7c077709dc : Universal (edge caa6023442428462e) 26 := by
  intro V _ R law room; exact single c9935f2f2958eea3e R law (by change 26≤_; omega)

theorem c95d92422d51a5da8 : Universal (edge ce1cb98a41093659a) 14 :=
  by_window ([c814d0b80a5856390, cdb9f454e5394d8f1, ca093896167d48850] : List (Rule (edge ce1cb98a41093659a))).get 14 0 7 (by decide) (by decide)

theorem c12c5737bac855a4c : Universal (edge c39afe76c488c9d33) 14 :=
  combine_pieces c39afe76c488c9d33 ce1cb98a41093659a c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inr 3, .inl 8, .inl 9]).get
    14 4 (by exact @c95d92422d51a5da8) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cba10265efbb6f8ec : Rule (edge c7ffe6933369c66a1) :=
  labelled_rule c7ffe6933369c66a1 c506505ea77394bb5 c39afe76c488c9d33 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c12c5737bac855a4c) (by decide) (by decide)

theorem c0e0f7e5e641fc1ab : Universal (edge c7ffe6933369c66a1) 28 := by
  intro V _ R law room; exact single cba10265efbb6f8ec R law (by change 28≤_; omega)

theorem s68pruned (j e : ℕ) (small : 12+j<22) (enough : s68coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c16a21055753ceb88) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8104381b255ee87c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cd8f90b391b188a6c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caa6023442428462e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cd1990e7c077709dc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7ffe6933369c66a1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c0e0f7e5e641fc1ab) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c52ee7b57ae8eba8e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c221500050bf7eecc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c48164e1f77e01188 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5a56d1ad0be00779) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca14ee3741abb9bbe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c389401deb2962334) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c24903fd0a0ce3502 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c7c00443991a056d4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c73dde39a52e1e48f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c086ca9904f78b92d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8c8a06945caf478 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cc4706b7c72517c9d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c58222d5a480186a9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c5204234368bb6b0b) (by omega)

theorem s68tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s68coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9471b4461b66227a)) (p:=8) (edge c16a21055753ceb88) {7} 3 ⟨s68labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c16a21055753ceb88) {7} (by exact @ccf785785e876dee8)
    (by omega) (by decide) (fun h => by exact @s68pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c88086a25b0c6a764 : Universal (edge cba9285e57a37f963) 16 :=
  by_window ([cd5584878dc8b2a4f, c7d186ea6d0f09d0b] : List (Rule (edge cba9285e57a37f963))).get 16 0 8 (by decide) (by decide)

theorem cb2be2b6a9108db85 : Universal (edge c64ca59d8f61264dc) 16 :=
  combine_pieces c64ca59d8f61264dc cba9285e57a37f963 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3]).get
    16 4 (by exact @c88086a25b0c6a764) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c70474653b55c4ef0 : Rule (edge c9471b4461b66227a) :=
  labelled_rule c9471b4461b66227a c506505ea77394bb5 c64ca59d8f61264dc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cb2be2b6a9108db85) (by decide) (by decide)

theorem c0b04037b573be0d6 : Universal (edge c9471b4461b66227a) 29 :=
  ScoreSeed.by_scores ([c70474653b55c4ef0, ccfb99d5f8c99c6bb] : List (Rule (edge c9471b4461b66227a))).get 29 12 15 (by decide) (PortOrder.turn_middle (D:=edge c9471b4461b66227a) (E:=edge ca7e90c0122d92d26) (by decide) c039d6830b8e50bbd (by decide))

theorem s68r0t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 0 0) 29 :=
  SingleCatalog.placed _ c9471b4461b66227a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0b04037b573be0d6) (by decide)

theorem cebbebdce3db6276d : Universal (edge cfd9d853d50a58803) 18 :=
  combine_pieces cfd9d853d50a58803 c2915f34f12035e6a c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    18 4 (by exact @c64067856b14138e2) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def caa0fbea0be04ac54 : Rule (edge c377f838d51693ee3) :=
  labelled_rule c377f838d51693ee3 c506505ea77394bb5 cfd9d853d50a58803 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cebbebdce3db6276d) (by decide) (by decide)

theorem c667e6384ed21bcde : Universal (edge c377f838d51693ee3) 31 :=
  ScoreSeed.by_scores ([caa0fbea0be04ac54, c4058d3da0ce35bb1] : List (Rule (edge c377f838d51693ee3))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge c377f838d51693ee3) (E:=edge c3b58cf9560647245) (by decide) c8cee720244836171 (by decide))

theorem s68r1t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c377f838d51693ee3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c667e6384ed21bcde) (by decide)

def ce1398598fa02cfe1 : Rule (edge c28d72bd76f952366) :=
  labelled_rule c28d72bd76f952366 c506505ea77394bb5 c9f1786ff7be1a760 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @caebba255383e2885) (by decide) (by decide)

theorem cd453742ec1fcc3cb : Universal (edge c28d72bd76f952366) 20 :=
  by_window ([ce1398598fa02cfe1, c2d88b679b8c12847] : List (Rule (edge c28d72bd76f952366))).get 20 0 10 (by decide) (by decide)

theorem c520d37e16cb532ce : Universal (edge c2455b6b24eec811b) 20 :=
  combine_pieces c2455b6b24eec811b c28d72bd76f952366 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 4 (by exact @cd453742ec1fcc3cb) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c40eb1a66ad074ab1 : Rule (edge cb45fb0fb688a35ec) :=
  labelled_rule cb45fb0fb688a35ec c506505ea77394bb5 c2455b6b24eec811b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c520d37e16cb532ce) (by decide) (by decide)

theorem cb854c919156e6c0e : Universal (edge cb45fb0fb688a35ec) 33 :=
  ScoreSeed.by_scores ([ccdbbbea3f94803da, c40eb1a66ad074ab1] : List (Rule (edge cb45fb0fb688a35ec))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge cb45fb0fb688a35ec) (E:=edge cd37633e142ac7426) (by decide) ca03121dea10dbf0b (by decide))

theorem s68r2t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cb45fb0fb688a35ec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb854c919156e6c0e) (by decide)

theorem c4dfe7b5e971cd50c : Universal (edge c4c70573a71a1d9a7) 22 :=
  by_window ([ce348ed9d4268bf03, c2ce95b7caa706234] : List (Rule (edge c4c70573a71a1d9a7))).get 22 0 10 (by decide) (by decide)

theorem c8b949dff2834a3f7 : Universal (edge c71f8fa7fcf488d41) 22 :=
  combine_pieces c71f8fa7fcf488d41 c4c70573a71a1d9a7 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @c4dfe7b5e971cd50c) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cbfdfae1b4d1ae37f : Rule (edge c1c24468e30af2c44) :=
  labelled_rule c1c24468e30af2c44 c506505ea77394bb5 c71f8fa7fcf488d41 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8b949dff2834a3f7) (by decide) (by decide)

theorem c94f088b90928d9e7 : Universal (edge c1c24468e30af2c44) 35 :=
  ScoreSeed.by_scores ([ccdff21c3afe97d30, cbfdfae1b4d1ae37f, c7aafcd0beca79728] : List (Rule (edge c1c24468e30af2c44))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c1c24468e30af2c44) (E:=edge c05b13449a2df1e80) (by decide) c5dd189a184ab35f3 (by decide))

theorem s68r3t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 3 0) 35 :=
  SingleCatalog.placed _ c1c24468e30af2c44 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c94f088b90928d9e7) (by decide)

theorem c10210dc7a7f8605b : Universal (edge cd239ab3cdf3c2730) 18 :=
  combine_pieces cd239ab3cdf3c2730 c67c7c4c61cbd6976 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @ca16789824b0ada41) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5ab9650cd1b78d56 : Rule (edge c7b8da36849eddc48) :=
  labelled_rule c7b8da36849eddc48 c506505ea77394bb5 cd239ab3cdf3c2730 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c10210dc7a7f8605b) (by decide) (by decide)

theorem ce9cc9db177dbaf03 : Universal (edge c7b8da36849eddc48) 24 :=
  by_window ([c1e37af21247a755d, c5ab9650cd1b78d56, c6bff3400b7592814] : List (Rule (edge c7b8da36849eddc48))).get 24 0 10 (by decide) (by decide)

theorem c0a474d3d4f072cde : Universal (edge c61cb0c7017feee63) 24 :=
  combine_pieces c61cb0c7017feee63 c7b8da36849eddc48 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 4 (by exact @ce9cc9db177dbaf03) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c1cd9eec637d99ff8 : Rule (edge c2416a0b978751b3b) :=
  labelled_rule c2416a0b978751b3b c506505ea77394bb5 c61cb0c7017feee63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c0a474d3d4f072cde) (by decide) (by decide)

theorem ce7c857067b37e60e : Universal (edge c2416a0b978751b3b) 37 :=
  ScoreSeed.by_scores ([cbe823f2920ee895a, c1cd9eec637d99ff8, c2fbba8d9fd562849, c2642fefb4abd9ef0] : List (Rule (edge c2416a0b978751b3b))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge c2416a0b978751b3b) (E:=edge cab2ac5d3b3e7bf2a) (by decide) ca21fa11e7cca9f77 (by decide))

theorem s68r4t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 4 0) 37 :=
  SingleCatalog.placed _ c2416a0b978751b3b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce7c857067b37e60e) (by decide)

theorem c40fb19dd8a6c2b1b : Universal (edge c0845670c970603e7) 20 :=
  combine_pieces c0845670c970603e7 cf782371f2e825ba7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @cc59fcac2be44b8b8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7ff95e097ff18cdd : Rule (edge cbc7b7a9b532ecd17) :=
  labelled_rule cbc7b7a9b532ecd17 c506505ea77394bb5 c0845670c970603e7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c40fb19dd8a6c2b1b) (by decide) (by decide)

theorem c69a313fbd4b7a020 : Universal (edge cbc7b7a9b532ecd17) 26 :=
  by_window ([ca8b072d80b02c3d6, c7ff95e097ff18cdd, ca1c53496e0713bb6] : List (Rule (edge cbc7b7a9b532ecd17))).get 26 0 10 (by decide) (by decide)

theorem cb0a545b1b77c0d3d : Universal (edge c85e278f51c5e1d37) 26 :=
  combine_pieces c85e278f51c5e1d37 cbc7b7a9b532ecd17 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 4 (by exact @c69a313fbd4b7a020) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c6262a0951fdce3d8 : Rule (edge c79d63f811de36f46) :=
  labelled_rule c79d63f811de36f46 c506505ea77394bb5 c85e278f51c5e1d37 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cb0a545b1b77c0d3d) (by decide) (by decide)

theorem c57e200492a53ef30 : Universal (edge c79d63f811de36f46) 39 :=
  ScoreSeed.by_scores ([cc40338f5956bec79, c6262a0951fdce3d8, c1c9ccaf111428e90, cb8bad23eb2ba846b] : List (Rule (edge c79d63f811de36f46))).get 39 17 19 (by decide) c09cca6f6f7d94980

theorem s68r5t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 5 0) 39 :=
  SingleCatalog.placed _ c79d63f811de36f46 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c57e200492a53ef30) (by decide)

theorem s68r6t0 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 6 0) 41 :=
  SingleCatalog.placed _ c47f8c6186dfeed1a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c4d016ae8469d65d6) (by decide)

theorem cd0855d6edba9f0c4 : Universal (edge cb9b49f75da6a284e) 16 :=
  combine_pieces cb9b49f75da6a284e ccbbd32d2a5d90fcf c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11]).get
    16 4 (by exact @c8a88f5428e751195) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def ce360aa784852fe7b : Rule (edge cb6fb09063bde7cb4) :=
  labelled_rule cb6fb09063bde7cb4 c506505ea77394bb5 cb9b49f75da6a284e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd0855d6edba9f0c4) (by decide) (by decide)

theorem c563b101d78b28626 : Universal (edge cb6fb09063bde7cb4) 31 :=
  ScoreSeed.by_scores ([ce360aa784852fe7b, c049045d56dd0d6d6] : List (Rule (edge cb6fb09063bde7cb4))).get 31 13 15 (by decide) c3a5548beb809664c

theorem s68r0t1 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 0 1) 31 :=
  SingleCatalog.placed _ cb6fb09063bde7cb4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c563b101d78b28626) (by decide)

theorem c4186492ad784ee64 : Universal (edge cf03624a0af817374) 19 :=
  combine_pieces cf03624a0af817374 ce8c7a1046f98bcad c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    19 4 (by exact @cb6c97d352ec45ba4) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c0a347fc1e4e1440f : Rule (edge c3ffe6394796d2385) :=
  labelled_rule c3ffe6394796d2385 c506505ea77394bb5 cf03624a0af817374 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c4186492ad784ee64) (by decide) (by decide)

theorem ce1b30d9b8c020c53 : Universal (edge c3ffe6394796d2385) 33 :=
  ScoreSeed.by_scores ([c0a347fc1e4e1440f, ca1205b9b657caf1a] : List (Rule (edge c3ffe6394796d2385))).get 33 14 18 (by decide) c86c964611dc8b34a

theorem s68r1t1 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 1 1) 33 :=
  SingleCatalog.placed _ c3ffe6394796d2385 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce1b30d9b8c020c53) (by decide)

theorem c41befbec836010ef : Universal (edge ca0405738b6a6ad31) 20 :=
  combine_pieces ca0405738b6a6ad31 cc92e3d985dd32e99 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    20 4 (by exact @cc0097e4f9614d104) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cbab0d1407a41a4ac : Rule (edge c1ace6c38828a08b6) :=
  labelled_rule c1ace6c38828a08b6 c506505ea77394bb5 ca0405738b6a6ad31 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c41befbec836010ef) (by decide) (by decide)

theorem c924f1ff707f0cbf6 : Universal (edge c1ace6c38828a08b6) 35 :=
  ScoreSeed.by_scores ([cbab0d1407a41a4ac, c3f592c05334cd197] : List (Rule (edge c1ace6c38828a08b6))).get 35 15 19 (by decide) c05d9ea44810f2571

theorem s68r2t1 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c1ace6c38828a08b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c924f1ff707f0cbf6) (by decide)

theorem cf226d84fa7bf44ca : Universal (edge c9a5e8b208ffe0dbb) 23 :=
  combine_pieces c9a5e8b208ffe0dbb caa81311501bf72ae c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @cbfe8c44d5a740ef7) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c64408d15dd1d12c4 : Rule (edge cd942126bf422492f) :=
  labelled_rule cd942126bf422492f c506505ea77394bb5 c9a5e8b208ffe0dbb ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cf226d84fa7bf44ca) (by decide) (by decide)

theorem cb471947f374d5e16 : Universal (edge cd942126bf422492f) 37 :=
  ScoreSeed.by_scores ([cc272fa213436b4b0, c64408d15dd1d12c4, ca848f1b4af48430d] : List (Rule (edge cd942126bf422492f))).get 37 16 19 (by decide) c6d04a4f2f5c61d18

theorem s68r3t1 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 3 1) 37 :=
  SingleCatalog.placed _ cd942126bf422492f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cb471947f374d5e16) (by decide)

theorem c7ef713cbf5572828 : Universal (edge cc17d691451f89314) 25 :=
  combine_pieces cc17d691451f89314 c853363fb582b2a90 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c95eb03c5b4b0b727) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c8a9edc9e72efd1cb : Rule (edge c0c5b52a3b5e84642) :=
  labelled_rule c0c5b52a3b5e84642 c506505ea77394bb5 cc17d691451f89314 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c7ef713cbf5572828) (by decide) (by decide)

theorem cce0da3ef1bea7422 : Universal (edge c0c5b52a3b5e84642) 39 :=
  ScoreSeed.by_scores ([cb98f7f38c7e78151, c8a9edc9e72efd1cb, c2096ff1d2c96fdb3, c52b627b35c550e8c] : List (Rule (edge c0c5b52a3b5e84642))).get 39 17 19 (by decide) cf217b151dbf25eb6

theorem s68r4t1 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 4 1) 39 :=
  SingleCatalog.placed _ c0c5b52a3b5e84642 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cce0da3ef1bea7422) (by decide)

theorem c1d92b4098726374a : Universal (edge c28fe4efb408c0f88) 15 :=
  combine_pieces c28fe4efb408c0f88 c48dce467bc428bae c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 2 (by exact @ca0c8c35e88c5f6b4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c884b18c36a3242c7 : Rule (edge c70d2a206a253cfc2) :=
  labelled_rule c70d2a206a253cfc2 c506505ea77394bb5 c28fe4efb408c0f88 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c1d92b4098726374a) (by decide) (by decide)

theorem c226c9c2f9cea60a2 : Universal (edge c70d2a206a253cfc2) 19 :=
  by_window ([cb6a865e139f1a1f6, c884b18c36a3242c7, c327c3df7936e3c8d] : List (Rule (edge c70d2a206a253cfc2))).get 19 0 8 (by decide) (by decide)

theorem cab9739388b23418b : Universal (edge cd9843e7d9036d13a) 19 :=
  combine_pieces cd9843e7d9036d13a c70d2a206a253cfc2 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    19 4 (by exact @c226c9c2f9cea60a2) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cba9d227afb6f82d0 : Rule (edge c4e0b0d43740c5078) :=
  labelled_rule c4e0b0d43740c5078 c506505ea77394bb5 cd9843e7d9036d13a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cab9739388b23418b) (by decide) (by decide)

theorem c62efe7ec71bbb38e : Universal (edge c4e0b0d43740c5078) 33 :=
  ScoreSeed.by_scores ([cba9d227afb6f82d0, cd90bd055eb056bcb] : List (Rule (edge c4e0b0d43740c5078))).get 33 14 18 (by decide) c86e3d9992fc4e286

theorem s68r0t2 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 0 2) 33 :=
  SingleCatalog.placed _ c4e0b0d43740c5078 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c62efe7ec71bbb38e) (by decide)

theorem c3e3bf663ebada844 : Universal (edge c12e7098e10970b69) 21 :=
  combine_pieces c12e7098e10970b69 c7643cd2978628243 c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c94b634604ff49df9) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c9a8cc91a09337a46 : Rule (edge cb44680fab6c86b06) :=
  labelled_rule cb44680fab6c86b06 c506505ea77394bb5 c12e7098e10970b69 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c3e3bf663ebada844) (by decide) (by decide)

theorem ce30cc9d54610899f : Universal (edge cb44680fab6c86b06) 35 :=
  ScoreSeed.by_scores ([c52c0c1d6debad432, c9a8cc91a09337a46, c4e0f8ede79214852] : List (Rule (edge cb44680fab6c86b06))).get 35 15 19 (by decide) c70765e5b97886e26

theorem s68r1t2 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 1 2) 35 :=
  SingleCatalog.placed _ cb44680fab6c86b06 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ce30cc9d54610899f) (by decide)

theorem c9e99529c621efd77 : Universal (edge cf82d86be0a2b9b0d) 23 :=
  combine_pieces cf82d86be0a2b9b0d c2a6a3971531a23fd c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @cb565fb5837621b1f) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def cc1480456982bfa0a : Rule (edge c12c2c7b49010246c) :=
  labelled_rule c12c2c7b49010246c c506505ea77394bb5 cf82d86be0a2b9b0d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c9e99529c621efd77) (by decide) (by decide)

theorem c4bbc89622faed9c0 : Universal (edge c12c2c7b49010246c) 37 :=
  ScoreSeed.by_scores ([cb6232f0f9f1466ed, cc1480456982bfa0a, cde987f9fb95f6fcd] : List (Rule (edge c12c2c7b49010246c))).get 37 16 19 (by decide) c5802d6f01beb3a7a

theorem s68r2t2 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 2 2) 37 :=
  SingleCatalog.placed _ c12c2c7b49010246c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c4bbc89622faed9c0) (by decide)

theorem c28e92d256a76e0f7 : Universal (edge cb74cf409d4639be6) 18 :=
  by_window ([cc9d242df182b17ab, c398ac2d507363e2f] : List (Rule (edge cb74cf409d4639be6))).get 18 0 7 (by decide) (by decide)

theorem c935c50382f3fc360 : Universal (edge ca6d88919ae2dc073) 18 :=
  combine_pieces ca6d88919ae2dc073 cb74cf409d4639be6 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 2 (by exact @c28e92d256a76e0f7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c082153946c0f6b3d : Rule (edge ca091c4ae3dfecaae) :=
  labelled_rule ca091c4ae3dfecaae c506505ea77394bb5 ca6d88919ae2dc073 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c935c50382f3fc360) (by decide) (by decide)

theorem cd80bc57db2aee3b1 : Universal (edge ca091c4ae3dfecaae) 21 :=
  by_window ([c8e95ca275a863b25, c082153946c0f6b3d] : List (Rule (edge ca091c4ae3dfecaae))).get 21 0 10 (by decide) (by decide)

theorem ca28c53be3c45e7e6 : Universal (edge cf23e07e4ea14b578) 21 :=
  combine_pieces cf23e07e4ea14b578 ca091c4ae3dfecaae c34c485c6517dd893 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @cd80bc57db2aee3b1) (by exact @c1b081e799af32f1d) (by decide) (by decide)

def c94a0a3285ec372ff : Rule (edge c0f20fa7c37b9e40f) :=
  labelled_rule c0f20fa7c37b9e40f c506505ea77394bb5 cf23e07e4ea14b578 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ca28c53be3c45e7e6) (by decide) (by decide)

theorem c6ad2d8792320eada : Universal (edge c0f20fa7c37b9e40f) 35 :=
  ScoreSeed.by_scores ([ccc89fae8eedb1311, c94a0a3285ec372ff, cb369947a696694e8] : List (Rule (edge c0f20fa7c37b9e40f))).get 35 15 19 (by decide) cd9cd4ea6c11ce066

theorem s68r0t3 : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true 0 3) 35 :=
  SingleCatalog.placed _ c0f20fa7c37b9e40f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c6ad2d8792320eada) (by decide)

theorem s68proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9471b4461b66227a) 8 true r t)
    (29+2*r+2*t+s68cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9471b4461b66227a) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s68cost r t)
  unfold s68cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s68r0t3 R ht
  exact s68tail r t _ (by omega) (by omega) R ht

noncomputable def s68 : SingleCatalog.Site :=
  ⟨"c16-206671685",c9471b4461b66227a,8,true,s68cost,0,s68cap,fun r t => by exact @s68proved r t⟩

theorem ce8cbd685f5cdb50d : Universal (edge c9e43b95d193e1884) 12 :=
  combine_pieces c9e43b95d193e1884 c282c1a6d5c6784e8 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c6f37ed2664ab98e3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c2039dcd622259745 : Rule (edge c5bfca1efc9fbb3dd) :=
  labelled_rule c5bfca1efc9fbb3dd c506505ea77394bb5 c9e43b95d193e1884 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @ce8cbd685f5cdb50d) (by decide) (by decide)

theorem c9d9a82458c12a760 : Universal (edge c5bfca1efc9fbb3dd) 16 :=
  by_window ([c2039dcd622259745, c4eba3ef666d81591, c17803033e7937a76] : List (Rule (edge c5bfca1efc9fbb3dd))).get 16 0 8 (by decide) (by decide)

theorem c8baf0ac8889299ba : Universal (edge c7bf675a39b218e87) 14 :=
  by_window ([c86c1497f287eba4d, ce77f2cffa405aad0, c5f0f069cf8e3c7e2] : List (Rule (edge c7bf675a39b218e87))).get 14 0 6 (by decide) (by decide)

theorem c83654b1616ab6e76 : Universal (edge c758de9b88fade6d6) 14 :=
  combine_pieces c758de9b88fade6d6 c7bf675a39b218e87 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 2 (by exact @c8baf0ac8889299ba) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cacc36c179814096b : Rule (edge c51e87897438e48b1) :=
  labelled_rule c51e87897438e48b1 c506505ea77394bb5 c758de9b88fade6d6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c83654b1616ab6e76) (by decide) (by decide)

theorem c11602598056857df : Universal (edge c51e87897438e48b1) 26 :=
  by_window ([cacc36c179814096b, c58c03a1a1f55d6a8] : List (Rule (edge c51e87897438e48b1))).get 26 0 12 (by decide) (by decide)

theorem c20b71bdd3b3945ce : Universal (edge c5d95968800e449ae) 16 :=
  combine_pieces c5d95968800e449ae c5bfca1efc9fbb3dd c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    16 2 (by exact @c9d9a82458c12a760) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c9a6449ff424ecbb4 : Rule (edge cf42566fac303fc2a) :=
  labelled_rule cf42566fac303fc2a c506505ea77394bb5 c5d95968800e449ae ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c20b71bdd3b3945ce) (by decide) (by decide)

def cc57eb0072963b75a : Rule (edge cf42566fac303fc2a) :=
  labelled_rule cf42566fac303fc2a ce7958b67b4d8b11b ce1cb98a41093659a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @c61f5e214561d07a1) (by exact @c95d92422d51a5da8) (by decide) (by decide)

theorem cc6b658d7df3ddc34 : Universal (edge cf42566fac303fc2a) 28 :=
  by_window ([c9a6449ff424ecbb4, cc57eb0072963b75a] : List (Rule (edge cf42566fac303fc2a))).get 28 0 14 (by decide) (by decide)

theorem cc301e0835e0f3e1f : Universal (edge cfc85c7b9f2f18b51) 16 :=
  combine_pieces cfc85c7b9f2f18b51 c5bfca1efc9fbb3dd c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    16 3 (by exact @c9d9a82458c12a760) (by exact @c23283b870e88006f) (by decide) (by decide)

def c786c1afaee23d6d1 : Rule (edge ca2f5f9415146475c) :=
  labelled_rule ca2f5f9415146475c c506505ea77394bb5 cfc85c7b9f2f18b51 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cc301e0835e0f3e1f) (by decide) (by decide)

theorem cb02671c2a6749b09 : Universal (edge ca2f5f9415146475c) 30 :=
  PortOrder.by_crossing ([c786c1afaee23d6d1] : List (Rule (edge ca2f5f9415146475c))).get ([ca0583b888e9018c7] : List (PortOrder.Rule (edge ca2f5f9415146475c))).get 30 15 (by decide) (by decide) (by decide)

theorem s72pruned (j e : ℕ) (small : 12+j<16) (enough : s72coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c5bfca1efc9fbb3dd) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0af02ae11bbce23e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6a352724b54ecb9c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c51e87897438e48b1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c11602598056857df) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf42566fac303fc2a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc6b658d7df3ddc34) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2f5f9415146475c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cb02671c2a6749b09) (by omega)

theorem s72tail (r t e : ℕ) (degree : 1≤r+2*t+e) (core : s72coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cb45fed082edb3814) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cb45fed082edb3814)) (p:=8) (edge c5bfca1efc9fbb3dd) {7} 3 ⟨s72labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=16) (a:=3+r) (extra:=e) (edge c5bfca1efc9fbb3dd) {7} (by exact @c9d9a82458c12a760)
    (by omega) (by decide) (fun h => by exact @s72pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c4dd6f94b9328043d : Rule (edge cb45fed082edb3814) :=
  labelled_rule cb45fed082edb3814 c333a878e83ea8d96 c5bfca1efc9fbb3dd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c9d9a82458c12a760) (by decide) (by decide)

theorem c98ccebbeeddf56a4 : Universal (edge c7ed0167bef9cf783) 20 :=
  combine_pieces c7ed0167bef9cf783 cf33979c40e57966b c74f2fd5e23d30d90 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 4 (by exact @c7254cfb730ee18f9) (by exact @c6ea225e13250ad2f) (by decide) (by decide)

def c008358b39053b0f4 : Rule (edge cb45fed082edb3814) :=
  labelled_rule cb45fed082edb3814 c506505ea77394bb5 c7ed0167bef9cf783 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c98ccebbeeddf56a4) (by decide) (by decide)

theorem c5af81743073009b7 : Universal (edge cb45fed082edb3814) 29 :=
  ScoreSeed.by_scores ([c63f2115642f19980, c4dd6f94b9328043d, c008358b39053b0f4] : List (Rule (edge cb45fed082edb3814))).get 29 12 15 (by decide) (PortOrder.turn_middle (D:=edge cb45fed082edb3814) (E:=edge caeb25dbe31417f9c) (by decide) c50ed144daec8f5ae (by decide))

theorem s72r0t0 : Universal (PendantPivot.Growth (edge cb45fed082edb3814) 8 true 0 0) 29 :=
  SingleCatalog.placed _ cb45fed082edb3814 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c5af81743073009b7) (by decide)

theorem s72proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cb45fed082edb3814) 8 true r t)
    (29+2*r+2*t+s72cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cb45fed082edb3814) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s72cost r t)
  unfold s72cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s72r0t0 R ht
  exact s72tail r t _ (by omega) (by omega) R ht

noncomputable def s72 : SingleCatalog.Site :=
  ⟨"c16-206673202",cb45fed082edb3814,8,true,s72cost,0,s72cap,fun r t => by exact @s72proved r t⟩

theorem c2579549390eef42f : Universal (edge ce5568b230f5978ae) 19 :=
  ScoreSeed.by_scores ([c2cb0bad1c8c7c43e, c143238d833bb9043, c36289fd072660588, cc6e1173bb55577e6] : List (Rule (edge ce5568b230f5978ae))).get 19 8 9 (by decide) cdabf9e6c89b0c927

theorem c4cba10aef1b4d532 : Universal (edge c1d7211c0242b2c4f) 19 :=
  combine_pieces c1d7211c0242b2c4f ce5568b230f5978ae c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    19 2 (by exact @c2579549390eef42f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c6c9466393211ca7b : Rule (edge cef7a1df44861bec5) :=
  labelled_rule cef7a1df44861bec5 c506505ea77394bb5 c1d7211c0242b2c4f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c4cba10aef1b4d532) (by decide) (by decide)

theorem c5ef50b9dddd4d2d4 : Universal (edge cef7a1df44861bec5) 28 :=
  by_window ([c83f62212e685bf8f, c6c9466393211ca7b] : List (Rule (edge cef7a1df44861bec5))).get 28 0 13 (by decide) (by decide)

theorem c63bc541478ba8605 : Universal (edge c5a556287a6760d57) 19 :=
  combine_pieces c5a556287a6760d57 ce5568b230f5978ae c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    19 3 (by exact @c2579549390eef42f) (by exact @c23283b870e88006f) (by decide) (by decide)

def ce1879af6c1bd1bc0 : Rule (edge c734086988003d6cb) :=
  labelled_rule c734086988003d6cb c506505ea77394bb5 c5a556287a6760d57 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c63bc541478ba8605) (by decide) (by decide)

theorem c72aca813429d7924 : Universal (edge c734086988003d6cb) 30 :=
  by_window ([ce1879af6c1bd1bc0, c2ba02f444afe967b] : List (Rule (edge c734086988003d6cb))).get 30 0 13 (by decide) (by decide)

theorem ce804c37712cf215d : Universal (edge c0b02fde8f0fa32f8) 19 :=
  combine_pieces c0b02fde8f0fa32f8 ce5568b230f5978ae c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    19 4 (by exact @c2579549390eef42f) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c32adfa6059a0afef : Rule (edge c119ff37259a22ece) :=
  labelled_rule c119ff37259a22ece c506505ea77394bb5 c0b02fde8f0fa32f8 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce804c37712cf215d) (by decide) (by decide)

theorem c57e6d36540f0cb37 : Universal (edge c119ff37259a22ece) 32 :=
  by_window ([c32adfa6059a0afef, c18429469c437e1aa] : List (Rule (edge c119ff37259a22ece))).get 32 0 13 (by decide) (by decide)

theorem cf253aadbbca4b5cf : Universal (edge c6d93e1c5ffab9e74) 19 :=
  combine_pieces c6d93e1c5ffab9e74 ce5568b230f5978ae c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    19 5 (by exact @c2579549390eef42f) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c40294960ae1bb60e : Rule (edge ca5bc13c7b41bafc3) :=
  labelled_rule ca5bc13c7b41bafc3 c506505ea77394bb5 c6d93e1c5ffab9e74 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cf253aadbbca4b5cf) (by decide) (by decide)

theorem c735f695a3c09bbc1 : Universal (edge ca5bc13c7b41bafc3) 34 :=
  by_window ([c40294960ae1bb60e, c085304a9ead6bfa8] : List (Rule (edge ca5bc13c7b41bafc3))).get 34 0 13 (by decide) (by decide)

theorem cc287b90154535895 : Universal (edge c7b3e739dbb78c8ba) 19 :=
  combine_pieces c7b3e739dbb78c8ba ce5568b230f5978ae c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    19 6 (by exact @c2579549390eef42f) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c0b7ec37c335b614a : Rule (edge c70ef7155e6c95516) :=
  labelled_rule c70ef7155e6c95516 c506505ea77394bb5 c7b3e739dbb78c8ba ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cc287b90154535895) (by decide) (by decide)

theorem c936c482e2d0cc428 : Universal (edge c70ef7155e6c95516) 36 :=
  by_window ([c0b7ec37c335b614a, c443b9e1be706bfc4] : List (Rule (edge c70ef7155e6c95516))).get 36 0 13 (by decide) (by decide)

theorem s82pruned (j e : ℕ) (small : 12+j<19) (enough : s82coreCost j≤e) :
    Universal (PendantPivot.Forward (edge ce5568b230f5978ae) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceebb0ce537ee3fce (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c15d7422849d5d4b7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cba75ec42f1c4323b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c10930dfe6b35cd07) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cef7a1df44861bec5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c5ef50b9dddd4d2d4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c734086988003d6cb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c72aca813429d7924) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c119ff37259a22ece (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c57e6d36540f0cb37) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca5bc13c7b41bafc3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c735f695a3c09bbc1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c70ef7155e6c95516 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c936c482e2d0cc428) (by omega)

theorem s82tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s82coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6d05ee82252188c6)) (p:=12) (edge ce5568b230f5978ae) {7} 3 ⟨s82labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge ce5568b230f5978ae) {7} (by exact @c2579549390eef42f)
    (by omega) (by decide) (fun h => by exact @s82pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c2bbef7c8a49c323e : Universal (edge cb9199c74ed7bbe4e) 18 :=
  by_window ([c91d5044e793b36e0, c016387ae3fa6e91e, c255c5be348ca5911] : List (Rule (edge cb9199c74ed7bbe4e))).get 18 1 8 (by decide) (by decide)

def c4a73f861dbbf7672 : Rule (edge c7f9714edd5a741f3) :=
  labelled_rule c7f9714edd5a741f3 c506505ea77394bb5 cb9199c74ed7bbe4e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c2bbef7c8a49c323e) (by decide) (by decide)

theorem cdd80e8141d8640b8 : Universal (edge c7f9714edd5a741f3) 20 :=
  by_window ([caaa809f8c61d5c63, c56e5450827c3ee8b, c4a73f861dbbf7672, ce07a7abcc1381783] : List (Rule (edge c7f9714edd5a741f3))).get 20 0 10 (by decide) (by decide)

def cd7ad5cc8d3089d56 : Rule (edge c548f162bae09fa00) :=
  labelled_rule c548f162bae09fa00 c506505ea77394bb5 c7f9714edd5a741f3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cdd80e8141d8640b8) (by decide) (by decide)

theorem cb30356d934c19419 : Universal (edge c548f162bae09fa00) 22 :=
  by_window ([c0a82c343a69f071f, cfaafc826a7c84f83, cd7ad5cc8d3089d56] : List (Rule (edge c548f162bae09fa00))).get 22 0 11 (by decide) (by decide)

def c0925a62f66512552 : Rule (edge c6d05ee82252188c6) :=
  labelled_rule c6d05ee82252188c6 c506505ea77394bb5 c548f162bae09fa00 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb30356d934c19419) (by decide) (by decide)

theorem ca932dc2adf4c8c0a : Universal (edge c6d05ee82252188c6) 29 :=
  by_window ([c4671883acc5f296e, c0925a62f66512552, c4a5041392986d721] : List (Rule (edge c6d05ee82252188c6))).get 29 0 13 (by decide) (by decide)

theorem s82r0t0 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c6d05ee82252188c6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ca932dc2adf4c8c0a) (by decide)

theorem ceb24841eeae8340b : Universal (edge cc94d1b85a6039edc) 18 :=
  combine_pieces cc94d1b85a6039edc c799d0a2e5ef17f6b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @cfc3a46b0d0626b37) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf18c93eb2ac92202 : Rule (edge c8303cb4b20d2727d) :=
  labelled_rule c8303cb4b20d2727d c333a878e83ea8d96 cc94d1b85a6039edc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @ceb24841eeae8340b) (by decide) (by decide)

theorem ca890503012d60e87 : Universal (edge c8303cb4b20d2727d) 31 :=
  by_window ([cf18c93eb2ac92202, c70b906d7d7023e67] : List (Rule (edge c8303cb4b20d2727d))).get 31 3 13 (by decide) (by decide)

theorem s82r1t0 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c8303cb4b20d2727d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ca890503012d60e87) (by decide)

theorem s82r2t0 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cacab606050b6b8d0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c0bc98e125a5ebe2d) (by decide)

theorem c347619bc8a6bc951 : Universal (edge c574004c967cab39a) 35 :=
  by_window ([cb83d6858d4bb5476, ce03736cf59306365] : List (Rule (edge c574004c967cab39a))).get 35 12 0 (by decide) (by decide)

theorem s82r3t0 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c574004c967cab39a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c347619bc8a6bc951) (by decide)

def ca33d479bbd54db21 : Rule (edge c6352d36c6740ae6b) :=
  labelled_rule c6352d36c6740ae6b c27167733e0302e56 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    11 0 (by exact @c08c949ea4b28b272) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca2e42476b2c013a7 : Universal (edge c6352d36c6740ae6b) 17 :=
  by_window ([ca33d479bbd54db21, c2f2e9eb9338c1fa2] : List (Rule (edge c6352d36c6740ae6b))).get 17 7 0 (by decide) (by decide)

theorem c52b60ba68ff57fa7 : Universal (edge c2f334953e6864ba8) 17 :=
  combine_pieces c2f334953e6864ba8 c6352d36c6740ae6b c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 1 (by exact @ca2e42476b2c013a7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c2533ab0c11df8646 : Rule (edge c4782b82370f0186e) :=
  labelled_rule c4782b82370f0186e c333a878e83ea8d96 c2f334953e6864ba8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 17 (by exact @c23283b870e88006f) (by exact @c52b60ba68ff57fa7) (by decide) (by decide)

theorem c1a5870601d914280 : Universal (edge c4782b82370f0186e) 31 :=
  by_window ([c2533ab0c11df8646, c32b7f1f6f90353d6] : List (Rule (edge c4782b82370f0186e))).get 31 3 13 (by decide) (by decide)

theorem s82r0t1 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c4782b82370f0186e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c1a5870601d914280) (by decide)

theorem c4503a9504dfb9aa2 : Universal (edge c8fc3e60ac232b680) 19 :=
  combine_pieces c8fc3e60ac232b680 ce5568b230f5978ae c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    19 1 (by exact @c2579549390eef42f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cfbfeff7ca4c618a1 : Rule (edge c3372294284d092cc) :=
  labelled_rule c3372294284d092cc c4038fb9b25c265fd c8fc3e60ac232b680 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3]).get
    4 19 (by exact @cc08c759421f57f75) (by exact @c4503a9504dfb9aa2) (by decide) (by decide)

theorem c6489b1831c03a025 : Universal (edge c3372294284d092cc) 33 :=
  by_window ([cfe1e34075cb050b8, cfbfeff7ca4c618a1] : List (Rule (edge c3372294284d092cc))).get 33 4 13 (by decide) (by decide)

theorem s82r1t1 : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c3372294284d092cc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c6489b1831c03a025) (by decide)

theorem s82proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true r t)
    (29+2*r+2*t+s82cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6d05ee82252188c6) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s82cost r t)
  unfold s82cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s82r1t1 R ht
  exact s82tail r t _ (by omega) (by omega) R ht

noncomputable def s82 : SingleCatalog.Site :=
  ⟨"c16-224298422",c6d05ee82252188c6,12,true,s82cost,0,s82cap,fun r t => by exact @s82proved r t⟩

theorem s109tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s109coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c002d60b1115d3a06)) (p:=12) (edge c9c26324fd1f6da96) {0} 3 ⟨s109labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c9c26324fd1f6da96) {0} (by exact @c18a047d44d580572)
    (by omega) (by decide) (fun h => by exact @s109pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s109r5t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 5 0) 39 :=
  SingleCatalog.placed _ cc528ee59d9f0f81c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce1ff4d288bf3e705) (by decide)

theorem ce221e37a312bf963 : Universal (edge c8436d031756ca05c) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8436d031756ca05c))).get ([cf2543153c90b7da3, c5850726382644c19] : List (PortOrder.Rule (edge c8436d031756ca05c))).get 41 20 (by decide) (by decide) (by decide)

theorem s109r6t0 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c8436d031756ca05c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ce221e37a312bf963) (by decide)

theorem s109r4t1 : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c64c9ce40724b0a50 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6db8f057d0e6f1bb) (by decide)

theorem s109proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true r t)
    (29+2*r+2*t+s109cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c002d60b1115d3a06) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s109cost r t)
  unfold s109cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s109r0t3 R ht
  exact s109tail r t _ (by omega) (by omega) R ht

noncomputable def s109 : SingleCatalog.Site :=
  ⟨"c16-328613536",c002d60b1115d3a06,12,true,s109cost,0,s109cap,fun r t => by exact @s109proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

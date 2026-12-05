import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x11
import Sumner_SingleLayer00x12
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x07
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x04
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c30808a88d260a89c : Universal (edge c6d1e29b939d94402) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6d1e29b939d94402))).get ([cf8475e854fbc82de, c99661866b20be367, c3ca6f90688c69394] : List (PortOrder.Rule (edge c6d1e29b939d94402))).get 36 18 (by decide) (by decide) (by decide)

theorem ce668f0718843bce5 : Universal (edge c56b00dbe27485236) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c56b00dbe27485236))).get ([c2672bdfbc36ed66b] : List (PortOrder.Rule (edge c56b00dbe27485236))).get 38 19 (by decide) (by decide) (by decide)

theorem s38pruned (j e : ℕ) (small : 12+j<20) (enough : s38coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c73fd7d8dbb23476a) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5ea9a8f7d3e4ea07 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c922036fe8fc92a70) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c69306e584706a449 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1a64b76cb658579e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1cfbe2f68ae274c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c14a96118a0403200) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5dfcc525b220da7f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c297b6c0883e2248c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb8baf8030c9ee437 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c71245365c570d9f8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0197c66d991064ba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cd754f9aa1c67493f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6d1e29b939d94402 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c30808a88d260a89c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c56b00dbe27485236 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce668f0718843bce5) (by omega)

theorem s38tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s38coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c4ad45b036838b27d)) (p:=3) (edge c73fd7d8dbb23476a) {2} 3 ⟨s38labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c73fd7d8dbb23476a) {2} (by exact @c95adfc7aa04ab1c7)
    (by omega) (by decide) (fun h => by exact @s38pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s38r0t0 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 0 0) 29 :=
  SingleCatalog.placed _ c4ad45b036838b27d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c2fd453e179c489c7) (by decide)

theorem s38r1t0 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 1 0) 31 :=
  SingleCatalog.placed _ cd8d7cd49e045951f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c47d05b53e0ba93eb) (by decide)

theorem c1cd0b0baa27bb67d : Universal (edge c95e5ab03a5625f61) 33 :=
  ScoreSeed.by_scores ([c2337ebcc71e3dfa7, c8446cb97c280d6c5, cdd30a812c2d5ff7c] : List (Rule (edge c95e5ab03a5625f61))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c95e5ab03a5625f61) (E:=edge c89ac226d75debb27) (by decide) cf4de23833df9a3e5 (by decide))

theorem s38r2t0 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 2 0) 33 :=
  SingleCatalog.placed _ c95e5ab03a5625f61 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c1cd0b0baa27bb67d) (by decide)

theorem c4526be1e211bf1c3 : Universal (edge c53f7fccb5829264e) 35 :=
  ScoreSeed.by_scores ([c52a79307562202fd, c6aa4a8a279f9db35, cdf8bb4706547caad] : List (Rule (edge c53f7fccb5829264e))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge c53f7fccb5829264e) (E:=edge c54914fbc4baa5a13) (by decide) c586018a25c1a37bc (by decide))

theorem s38r3t0 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 3 0) 35 :=
  SingleCatalog.placed _ c53f7fccb5829264e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4526be1e211bf1c3) (by decide)

theorem cbb5344041e08b704 : Universal (edge c7f734e7641fa5812) 37 :=
  ScoreSeed.by_scores ([cf779ed542b6cc9cf, c4328209f66ea6f72, c588c8bfb4a9b6ffd] : List (Rule (edge c7f734e7641fa5812))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge c7f734e7641fa5812) (E:=edge c7a7facdece775dd9) (by decide) c5298362fd929fbef (by decide))

theorem s38r4t0 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 4 0) 37 :=
  SingleCatalog.placed _ c7f734e7641fa5812 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cbb5344041e08b704) (by decide)

theorem s38r0t1 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 0 1) 31 :=
  SingleCatalog.placed _ c9b4eeaea80f09453 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9e6f423120286c9a) (by decide)

def cc756157af77fbe71 : Rule (edge c62184c68ff890d51) :=
  labelled_rule c62184c68ff890d51 c4038fb9b25c265fd cd2ea45b97d15e8c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c38c3ff4df051169a) (by decide) (by decide)

theorem c09260f0d07c44b83 : Universal (edge c62184c68ff890d51) 33 :=
  ScoreSeed.by_scores ([c7bdd887f44ad4038, c621996454d20c229, cc756157af77fbe71] : List (Rule (edge c62184c68ff890d51))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c62184c68ff890d51) (E:=edge c24bf7639b17debff) (by decide) c6868afe3ae873356 (by decide))

theorem s38r1t1 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 1 1) 33 :=
  SingleCatalog.placed _ c62184c68ff890d51 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c09260f0d07c44b83) (by decide)

def caa47c7ed35d1f0cc : Rule (edge ceb989208f5822c67) :=
  labelled_rule ceb989208f5822c67 c23c160a343dda29e cd2ea45b97d15e8c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c38c3ff4df051169a) (by decide) (by decide)

theorem c3ba05ee73606ebee : Universal (edge ceb989208f5822c67) 35 :=
  ScoreSeed.by_scores ([c299dd2a3feace20e, c81e09a03e90a2083, caa47c7ed35d1f0cc] : List (Rule (edge ceb989208f5822c67))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge ceb989208f5822c67) (E:=edge cb0194c234809349c) (by decide) ce81c498c18520393 (by decide))

theorem s38r2t1 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 2 1) 35 :=
  SingleCatalog.placed _ ceb989208f5822c67 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c3ba05ee73606ebee) (by decide)

def cb7de218686e54871 : Rule (edge c8d0c1726607666aa) :=
  labelled_rule c8d0c1726607666aa c333a878e83ea8d96 c77bace34d6986440 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c4bd48a92abd8ffb1) (by decide) (by decide)

theorem c5d7c365049423c33 : Universal (edge c8d0c1726607666aa) 33 :=
  ScoreSeed.by_scores ([c7154032c272b26e0, c31bb182d512811ca, cb7de218686e54871] : List (Rule (edge c8d0c1726607666aa))).get 33 14 19 (by decide) (PortOrder.turn_middle (D:=edge c8d0c1726607666aa) (E:=edge cc6716df3a29b69b0) (by decide) cf0ea3917821fd39c (by decide))

theorem s38r0t2 : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true 0 2) 33 :=
  SingleCatalog.placed _ c8d0c1726607666aa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5d7c365049423c33) (by decide)

theorem s38proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true r t)
    (29+2*r+2*t+s38cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c4ad45b036838b27d) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s38cost r t)
  unfold s38cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s38r0t2 R ht
  exact s38tail r t _ (by omega) (by omega) R ht

noncomputable def s38 : SingleCatalog.Site :=
  ⟨"c16-118500072",c4ad45b036838b27d,3,true,s38cost,0,s38cap,fun r t => by exact @s38proved r t⟩

theorem s54tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s54coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c0e106581d1ad2901)) (p:=12) (edge c427fa205ae60c98c) {0} 3 ⟨s54labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c427fa205ae60c98c) {0} (by exact @c88731c63056a064e)
    (by omega) (by decide) (fun h => by exact @s54pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c7fb05a8d70769ce7 : Rule (edge cf017c977bedeb8ea) :=
  labelled_rule cf017c977bedeb8ea c506505ea77394bb5 c507789983f03938b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cc3af40c761cbdf68) (by decide) (by decide)

theorem ca162c1daf467cc77 : Universal (edge cf017c977bedeb8ea) 26 :=
  ScoreSeed.by_scores ([c66520972a039d317, c7fb05a8d70769ce7, ccfff33c2a9a2be50] : List (Rule (edge cf017c977bedeb8ea))).get 26 11 13 (by decide) (PortOrder.turn_middle (D:=edge cf017c977bedeb8ea) (E:=edge cb829ee7b39038698) (by decide) c50345e648b2bb06c (by decide))

theorem c07dd5a4f6ecb4b88 : Universal (edge ca8c351df45fccf82) 26 :=
  combine_pieces ca8c351df45fccf82 cf017c977bedeb8ea ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 4 (by exact @ca162c1daf467cc77) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cbe99538678e0f72d : Rule (edge cf77bd94d8c171395) :=
  labelled_rule cf77bd94d8c171395 c506505ea77394bb5 ca8c351df45fccf82 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c07dd5a4f6ecb4b88) (by decide) (by decide)

theorem c83159ddfb9b1eb4c : Universal (edge cf77bd94d8c171395) 35 :=
  ScoreSeed.by_scores ([c8ab73143b7f24632, cbe99538678e0f72d, cc38fadc609af9f3c] : List (Rule (edge cf77bd94d8c171395))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge cf77bd94d8c171395) (E:=edge caa552cb2a2477cb0) (by decide) ce0b65fca592855af (by decide))

theorem s54r3t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cf77bd94d8c171395 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c83159ddfb9b1eb4c) (by decide)

def cc791447c0da14872 : Rule (edge cf1fe41bd5b7351c6) :=
  labelled_rule cf1fe41bd5b7351c6 c506505ea77394bb5 cf44ed8d5cf0e28a6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c685083fc61dc11ea) (by decide) (by decide)

theorem cf9ec23b6e170b5e3 : Universal (edge cf1fe41bd5b7351c6) 28 :=
  by_window ([cc791447c0da14872, ca5659a34f84bed05] : List (Rule (edge cf1fe41bd5b7351c6))).get 28 0 14 (by decide) (by decide)

theorem c5337a5209fca229e : Universal (edge cd11e8db5f5ddf64e) 28 :=
  combine_pieces cd11e8db5f5ddf64e cf1fe41bd5b7351c6 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 4 (by exact @cf9ec23b6e170b5e3) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c949bc9dd31cf1dce : Rule (edge c2dbcb521e7f35929) :=
  labelled_rule c2dbcb521e7f35929 c506505ea77394bb5 cd11e8db5f5ddf64e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c5337a5209fca229e) (by decide) (by decide)

theorem c468b856235327ae4 : Universal (edge c2dbcb521e7f35929) 37 :=
  ScoreSeed.by_scores ([c0c150a51c39a9bc2, c949bc9dd31cf1dce, ccbc48718ef10c5df] : List (Rule (edge c2dbcb521e7f35929))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c2dbcb521e7f35929) (E:=edge c4b6cc80d24099a61) (by decide) cbb53c8edd2113655 (by decide))

theorem s54r4t0 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c2dbcb521e7f35929 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c468b856235327ae4) (by decide)

theorem s54r4t1 : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c7f5bf6fa52743785 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6e468b8c0dc1f951) (by decide)

theorem s54proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true r t)
    (29+2*r+2*t+s54cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c0e106581d1ad2901) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s54cost r t)
  unfold s54cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s54r0t3 R ht
  exact s54tail r t _ (by omega) (by omega) R ht

noncomputable def s54 : SingleCatalog.Site :=
  ⟨"c16-133620802",c0e106581d1ad2901,12,true,s54cost,1,s54cap,fun r t => by exact @s54proved r t⟩

theorem s96tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s96coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge ccddf7a3a4c535941)) (p:=7) (edge c2d79b75f07c5da4b) {2} 3 ⟨s96labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c2d79b75f07c5da4b) {2} (by exact @c78ea424d003fae49)
    (by omega) (by decide) (fun h => by exact @s96pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem ccfcfede54b513432 : Universal (edge c39e86713ef55dd93) 33 :=
  ScoreSeed.by_scores ([c10ad978855724029, c8562b9c04999047c] : List (Rule (edge c39e86713ef55dd93))).get 33 14 20 (by decide) (PortOrder.turn_middle (D:=edge c39e86713ef55dd93) (E:=edge cf24d179d55cc70e9) (by decide) c3d8bba1a67f1f7dc (by decide))

theorem s96r2t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 2 0) 33 :=
  SingleCatalog.placed _ c39e86713ef55dd93 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ccfcfede54b513432) (by decide)

theorem cb5349c1c6fc7bf5e : Universal (edge ca1acc7f9c4951c7e) 22 :=
  combine_pieces ca1acc7f9c4951c7e c5607a92330ea54c1 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11]).get
    19 10 (by exact @cfed6736de6fd3360) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c11df1878f7913237 : Rule (edge cf21e6e5cf67db34e) :=
  labelled_rule cf21e6e5cf67db34e c506505ea77394bb5 ca1acc7f9c4951c7e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb5349c1c6fc7bf5e) (by decide) (by decide)

theorem c6b2e47c7c3cfb5db : Universal (edge cf21e6e5cf67db34e) 36 :=
  ScoreSeed.by_scores ([cbb651d2259c8f8a8, c11df1878f7913237] : List (Rule (edge cf21e6e5cf67db34e))).get 36 16 21 (by decide) c4f5bc727db0ed4a5

theorem s96r3t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 3 0) 36 :=
  SingleCatalog.placed _ cf21e6e5cf67db34e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c6b2e47c7c3cfb5db) (by decide)

def c85dc76918ce99605 : Rule (edge cc2259baac7f8356d) :=
  labelled_rule cc2259baac7f8356d c506505ea77394bb5 cad3c344f431f66dc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c1b500e6e94683d90) (by decide) (by decide)

theorem c2fd7991313050317 : Universal (edge cc2259baac7f8356d) 37 :=
  ScoreSeed.by_scores ([c25a9eaccccbc3ed3, c85dc76918ce99605, c31f6d9bf34b58c6d] : List (Rule (edge cc2259baac7f8356d))).get 37 16 21 (by decide) (PortOrder.turn_middle (D:=edge cc2259baac7f8356d) (E:=edge c1b529071774e490a) (by decide) c1d0770f1faa9f4a3 (by decide))

theorem s96r4t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 4 0) 37 :=
  SingleCatalog.placed _ cc2259baac7f8356d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2fd7991313050317) (by decide)

def cfd205540e730c6b4 : Rule (edge c9fe27194a80ee331) :=
  labelled_rule c9fe27194a80ee331 c506505ea77394bb5 c61b31227800fdc25 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c15af35055b9b9fa4) (by decide) (by decide)

theorem c2980ea9bc7c3f81f : Universal (edge c9fe27194a80ee331) 39 :=
  ScoreSeed.by_scores ([c6c8079c85651bfc2, cfd205540e730c6b4, ce735a01c5d1b7f2d] : List (Rule (edge c9fe27194a80ee331))).get 39 17 21 (by decide) (PortOrder.turn_middle (D:=edge c9fe27194a80ee331) (E:=edge cc5068d8a159caaed) (by decide) c2e9d90992dc264b4 (by decide))

theorem s96r5t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 5 0) 39 :=
  SingleCatalog.placed _ c9fe27194a80ee331 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c2980ea9bc7c3f81f) (by decide)

theorem c5210ac714751203d : Universal (edge c684b7b35413cd8c2) 26 :=
  LeafCertificates.relabel c684b7b35413cd8c2 c1d0a5ce3e737cf8a ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14]).get true (by decide) (by decide) (by exact @c3eaf0584eb41f68f) (by decide)

theorem c2f6082ea2679b6db : Universal (edge cf68d9853bb6c873d) 26 :=
  combine_pieces cf68d9853bb6c873d c684b7b35413cd8c2 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 10 (by exact @c5210ac714751203d) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c257fde603ae91f31 : Rule (edge c7333ddd063748a21) :=
  labelled_rule c7333ddd063748a21 c506505ea77394bb5 cf68d9853bb6c873d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c2f6082ea2679b6db) (by decide) (by decide)

theorem c890a7686facb3bbb : Universal (edge c7333ddd063748a21) 41 :=
  ScoreSeed.by_scores ([cb6effb4017584dc3, c257fde603ae91f31, cc70930c86fd5777d] : List (Rule (edge c7333ddd063748a21))).get 41 18 21 (by decide) (PortOrder.turn_middle (D:=edge c7333ddd063748a21) (E:=edge c2c297ccd80e2a92b) (by decide) cb6c8e271e3ae5bff (by decide))

theorem s96r6t0 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 6 0) 41 :=
  SingleCatalog.placed _ c7333ddd063748a21 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c890a7686facb3bbb) (by decide)

theorem c331509d2e707d9f8 : Universal (edge cd32076d1f9d9781a) 20 :=
  combine_pieces cd32076d1f9d9781a c680ae78eb4aa5273 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inr 3, .inl 11, .inl 12]).get
    20 6 (by exact @cdb287031e26ab5e6) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c4a58db0b20c40ea1 : Rule (edge c9c4b9153c3a248db) :=
  labelled_rule c9c4b9153c3a248db c506505ea77394bb5 cd32076d1f9d9781a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c331509d2e707d9f8) (by decide) (by decide)

theorem ca22449f65d107494 : Universal (edge c9c4b9153c3a248db) 33 :=
  ScoreSeed.by_scores ([c3221e4d0d59679a2, c4a58db0b20c40ea1] : List (Rule (edge c9c4b9153c3a248db))).get 33 14 19 (by decide) c4a45b196f3b1875a

theorem s96r1t1 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 1 1) 33 :=
  SingleCatalog.placed _ c9c4b9153c3a248db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ca22449f65d107494) (by decide)

def ca9fdf144c0e695b5 : Rule (edge cbc24d2915519006c) :=
  labelled_rule cbc24d2915519006c c506505ea77394bb5 c2f610050cc7e7649 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c6eb7834fe3422f9a) (by decide) (by decide)

theorem c1383215ec06526cc : Universal (edge cbc24d2915519006c) 36 :=
  ScoreSeed.by_scores ([c5b8a76b0646e406a, ca9fdf144c0e695b5] : List (Rule (edge cbc24d2915519006c))).get 36 16 21 (by decide) c6b7d082409c5532a

theorem s96r2t1 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 2 1) 36 :=
  SingleCatalog.placed _ cbc24d2915519006c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c1383215ec06526cc) (by decide)

theorem c636a3a359b012338 : Universal (edge ca946d7d9418f5f2f) 23 :=
  combine_pieces ca946d7d9418f5f2f cd0f78e45e6857cd5 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 10 (by exact @c0aef70e4f041f93c) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def ccf30489ddd30415b : Rule (edge c6fc7e6abba4b3a41) :=
  labelled_rule c6fc7e6abba4b3a41 c506505ea77394bb5 ca946d7d9418f5f2f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c636a3a359b012338) (by decide) (by decide)

theorem cf65cab0d3d3b3bdf : Universal (edge c6fc7e6abba4b3a41) 37 :=
  ScoreSeed.by_scores ([c2148f07b65abd2b9, ccf30489ddd30415b, cf89176e60a882d4c] : List (Rule (edge c6fc7e6abba4b3a41))).get 37 16 21 (by decide) cfd9fb90b8390ff87

theorem s96r3t1 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 3 1) 37 :=
  SingleCatalog.placed _ c6fc7e6abba4b3a41 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cf65cab0d3d3b3bdf) (by decide)

theorem caffecfa10ed83154 : Universal (edge cc992c563857e4e72) 23 :=
  LeafCertificates.relabel cc992c563857e4e72 c131a271f6d404c95 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12, 13]).get true (by decide) (by decide) (by exact @c1149b38888944d31) (by decide)

theorem c06fe4b40ec6709b7 : Universal (edge cc40a451423cdf3cd) 24 :=
  combine_pieces cc40a451423cdf3cd cc992c563857e4e72 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 10 (by exact @caffecfa10ed83154) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def ccfd3e9a28db6df72 : Rule (edge c80db3b3e52a57df1) :=
  labelled_rule c80db3b3e52a57df1 c506505ea77394bb5 cc40a451423cdf3cd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c06fe4b40ec6709b7) (by decide) (by decide)

theorem ce7072b927f0b3bf6 : Universal (edge c80db3b3e52a57df1) 39 :=
  ScoreSeed.by_scores ([c49edae28925e5606, ccfd3e9a28db6df72, c2ebf6422eb26ae93] : List (Rule (edge c80db3b3e52a57df1))).get 39 17 21 (by decide) c1f1e898aaa9eab8f

theorem s96r4t1 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 4 1) 39 :=
  SingleCatalog.placed _ c80db3b3e52a57df1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce7072b927f0b3bf6) (by decide)

def c547421c6057d502c : Rule (edge c1494fb302915817a) :=
  labelled_rule c1494fb302915817a c506505ea77394bb5 c49932a6d1b5613b6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c9c5a0ac3ceeb162d) (by decide) (by decide)

theorem c96f2345787f95f3a : Universal (edge c1494fb302915817a) 33 :=
  ScoreSeed.by_scores ([cddede9e1546b1599, c547421c6057d502c] : List (Rule (edge c1494fb302915817a))).get 33 14 20 (by decide) c5c583df4c9530460

theorem s96r0t2 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 0 2) 33 :=
  SingleCatalog.placed _ c1494fb302915817a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c96f2345787f95f3a) (by decide)

def cc9c51be69655e4ac : Rule (edge cc50aaf290e00fad4) :=
  labelled_rule cc50aaf290e00fad4 c506505ea77394bb5 c0b4c97aa66e029c0 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cd14812e94efe2938) (by decide) (by decide)

theorem c914ed572ef0788a4 : Universal (edge cc50aaf290e00fad4) 36 :=
  PortOrder.by_crossing ([cc9c51be69655e4ac] : List (Rule (edge cc50aaf290e00fad4))).get ([ca54d848f210cf14e] : List (PortOrder.Rule (edge cc50aaf290e00fad4))).get 36 18 (by decide) (by decide) (by decide)

theorem s96r1t2 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 1 2) 36 :=
  SingleCatalog.placed _ cc50aaf290e00fad4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c914ed572ef0788a4) (by decide)

theorem c5d2dd4e845fdd3bf : Universal (edge c6eb0675f383801b3) 20 :=
  LeafCertificates.relabel c6eb0675f383801b3 ce37c9c1d01647fd3 ([0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 12]).get true (by decide) (by decide) (by exact @c0be56d304f926a86) (by decide)

theorem c391883cf39e44add : Universal (edge c0a52bc4740e01d39) 23 :=
  combine_pieces c0a52bc4740e01d39 c6eb0675f383801b3 c3ff229ff4fee737b ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 10 (by exact @c5d2dd4e845fdd3bf) (by exact @ce7a12374f1d9759f) (by decide) (by decide)

def c18156ee7d19344db : Rule (edge c2912ff79c399f5e1) :=
  labelled_rule c2912ff79c399f5e1 c506505ea77394bb5 c0a52bc4740e01d39 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c391883cf39e44add) (by decide) (by decide)

theorem ce6673c9cdbd12e4c : Universal (edge c2912ff79c399f5e1) 37 :=
  ScoreSeed.by_scores ([c0fe7286458e114cf, c18156ee7d19344db, c06e375c0f233f677] : List (Rule (edge c2912ff79c399f5e1))).get 37 16 21 (by decide) cb2c1f02b3736012a

theorem s96r2t2 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 2 2) 37 :=
  SingleCatalog.placed _ c2912ff79c399f5e1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @ce6673c9cdbd12e4c) (by decide)

theorem c8ca5f3c074683ba7 : Universal (edge cbd9fbdd3350d205c) 22 :=
  combine_pieces cbd9fbdd3350d205c c3ff229ff4fee737b c8af9e2d16c40ba7a ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 9, .inr 10, .inr 11]).get
    10 16 (by exact @ce7a12374f1d9759f) (by exact @c48e32f32ac82bdb6) (by decide) (by decide)

def c788528f19f965cca : Rule (edge cc72ac3d7dcaa9643) :=
  labelled_rule cc72ac3d7dcaa9643 c506505ea77394bb5 cbd9fbdd3350d205c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c8ca5f3c074683ba7) (by decide) (by decide)

theorem c79051ee0ea44f018 : Universal (edge cc72ac3d7dcaa9643) 35 :=
  PortOrder.by_crossing ([c788528f19f965cca] : List (Rule (edge cc72ac3d7dcaa9643))).get ([c460fe9eb98521486, c6f95f210eac4a47e] : List (PortOrder.Rule (edge cc72ac3d7dcaa9643))).get 35 17 (by decide) (by decide) (by decide)

theorem s96r0t3 : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true 0 3) 35 :=
  SingleCatalog.placed _ cc72ac3d7dcaa9643 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c79051ee0ea44f018) (by decide)

theorem s96proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true r t)
    (29+2*r+2*t+s96cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ccddf7a3a4c535941) 7 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s96cost r t)
  unfold s96cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s96r0t3 R ht
  exact s96tail r t _ (by omega) (by omega) R ht

noncomputable def s96 : SingleCatalog.Site :=
  ⟨"c16-313771277",ccddf7a3a4c535941,7,true,s96cost,1,s96cap,fun r t => by exact @s96proved r t⟩

theorem c2cba6db3152f223d : Universal (edge c23c26e447ae3a9fb) 21 :=
  ScoreSeed.by_scores ([c8c2997ec69879a2e, c953a2ae2611f5383] : List (Rule (edge c23c26e447ae3a9fb))).get 21 8 10 (by decide) c19570763b2379037

theorem cde6515e823b8ed31 : Universal (edge c514858d3d2ea89de) 28 :=
  PortOrder.by_crossing ([c7da2e60956ffa741] : List (Rule (edge c514858d3d2ea89de))).get ([c0f6e23dc787f8d03, c3893b8d74b6b88cc] : List (PortOrder.Rule (edge c514858d3d2ea89de))).get 28 14 (by decide) (by decide) (by decide)

theorem cfbf4586f413de882 : Universal (edge c02a4b64662278892) 18 :=
  ScoreSeed.by_scores ([ca75df9495e57c4f1, cc2fafb646ea04c6c, c61d31fc7163e81db, c1b2bbc07dbb84f7e] : List (Rule (edge c02a4b64662278892))).get 18 8 9 (by decide) c5cadba57e217bbab

theorem c3a7341dc4214a037 : Universal (edge c463a99c847414879) 18 :=
  combine_pieces c463a99c847414879 c02a4b64662278892 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @cfbf4586f413de882) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c3143e021aadcaf94 : Rule (edge caaa6dadfcdc068ae) :=
  labelled_rule caaa6dadfcdc068ae c463a99c847414879 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @c3a7341dc4214a037) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c9625adceb71b25ef : Universal (edge caaa6dadfcdc068ae) 30 :=
  ScoreSeed.by_scores ([c16fbd18fed401026, c3143e021aadcaf94] : List (Rule (edge caaa6dadfcdc068ae))).get 30 12 16 (by decide) ce10fa17fbe154609

theorem c59101f2aae0e8938 : Universal (edge c24bbeaad0c716cbd) 18 :=
  combine_pieces c24bbeaad0c716cbd cd5c13f35ad128b7e ce9a9fe1773e586bb ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @c90b7f1c144147572) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

def c76099dc2c729ee59 : Rule (edge c565bf87aed9999c1) :=
  labelled_rule c565bf87aed9999c1 c24bbeaad0c716cbd c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 1 (by exact @c59101f2aae0e8938) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5b4bea749a90c03a : Universal (edge c4e87b02561fa946d) 21 :=
  ScoreSeed.by_scores ([cfd077074b1ef46e0, ce9cf8877338e106d, c7fbce4a33334a4be] : List (Rule (edge c4e87b02561fa946d))).get 21 9 10 (by decide) c74cd75039fddb93f

theorem c4c28f33355cacedb : Universal (edge cf069e8d33df16886) 21 :=
  combine_pieces cf069e8d33df16886 c4e87b02561fa946d c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 6 (by exact @c5b4bea749a90c03a) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c96f60e5cb655b3f4 : Rule (edge c565bf87aed9999c1) :=
  labelled_rule c565bf87aed9999c1 cf069e8d33df16886 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    21 0 (by exact @c4c28f33355cacedb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1dafef8dd948c0e5 : Universal (edge c565bf87aed9999c1) 32 :=
  ScoreSeed.by_scores ([c663b4761d5d8b211, c76099dc2c729ee59, c96f60e5cb655b3f4] : List (Rule (edge c565bf87aed9999c1))).get 32 14 17 (by decide) c1e7b67e1177447e0

theorem c39f7a11c0a53a212 : Universal (edge c4bde060c9e833139) 20 :=
  combine_pieces c4bde060c9e833139 cd5c13f35ad128b7e c21d6b4b6e2e72874 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 10 (by exact @c90b7f1c144147572) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

def c50d11edab0e44495 : Rule (edge c4efce6a3164c1c0c) :=
  labelled_rule c4efce6a3164c1c0c c4bde060c9e833139 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 1 (by exact @c39f7a11c0a53a212) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cdc9635e56718bf71 : Rule (edge ca428f25f95da1f39) :=
  labelled_rule ca428f25f95da1f39 c4bde060c9e833139 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @c39f7a11c0a53a212) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c346a7f82a808b7b7 : Universal (edge ca428f25f95da1f39) 32 :=
  ScoreSeed.by_scores ([c5d59352fe7c64803, cdc9635e56718bf71] : List (Rule (edge ca428f25f95da1f39))).get 32 12 17 (by decide) c9ba678edc2074352

def c8d9194fa8d985321 : Rule (edge c4efce6a3164c1c0c) :=
  labelled_rule c4efce6a3164c1c0c ca428f25f95da1f39 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    32 0 (by exact @c346a7f82a808b7b7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c4017aa5ef4e1c7e1 : Universal (edge c4efce6a3164c1c0c) 34 :=
  ScoreSeed.by_scores ([c1a275b405df34c2f, c50d11edab0e44495, c8d9194fa8d985321] : List (Rule (edge c4efce6a3164c1c0c))).get 34 14 18 (by decide) cf0be916421cc950a

theorem cf53b81cd765a8c2e : Universal (edge cb1e7038dc332a13c) 22 :=
  combine_pieces cb1e7038dc332a13c cd5c13f35ad128b7e c66fe8c4eedcf99b7 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    18 12 (by exact @c90b7f1c144147572) (by exact @c05e2d8f6662d9e7a) (by decide) (by decide)

def c610062549c828c7f : Rule (edge c101c4301e13bcf2f) :=
  labelled_rule c101c4301e13bcf2f cb1e7038dc332a13c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    22 1 (by exact @cf53b81cd765a8c2e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c8ea9e3c9e4fffb33 : Universal (edge c4dec772117dcb822) 25 :=
  ScoreSeed.by_scores ([c6d17659378f3ea0a, cabb06a6f40f2dbe5, c3f765bcdf84fb5b8] : List (Rule (edge c4dec772117dcb822))).get 25 11 12 (by decide) c5e9c603c2b62c141

theorem c5a537b1813b24da7 : Universal (edge c6ebc2806303b9d09) 25 :=
  combine_pieces c6ebc2806303b9d09 c4dec772117dcb822 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    25 6 (by exact @c8ea9e3c9e4fffb33) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c1b6ba3fef6b55810 : Rule (edge c101c4301e13bcf2f) :=
  labelled_rule c101c4301e13bcf2f c6ebc2806303b9d09 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    25 0 (by exact @c5a537b1813b24da7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf42a02fcbdc3b1c8 : Universal (edge c101c4301e13bcf2f) 36 :=
  ScoreSeed.by_scores ([c8f6e269d3b85935b, c610062549c828c7f, c1b6ba3fef6b55810] : List (Rule (edge c101c4301e13bcf2f))).get 36 14 19 (by decide) cf6fab7fdd65503a8

noncomputable def c024b4528feea8dff : PortOrder.Rule (edge c9a8cc99f2405e498) :=
  PortOrder.labelled c9a8cc99f2405e498 (PortOrder.four 0 7 10 1) (PortOrder.four 0 7 18 1) (PortOrder.four 0 18 18 11)
    (PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd5c13f35ad128b7e c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c8fc51f7eb37c7936 cd5c13f35ad128b7e c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @c9a42a21c55c730d0) (by exact @c90b7f1c144147572) (by exact @cd06fbaed28e3fe49))
    ccc70c2f56c1f6475 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9a8cc99f2405e498.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c8fc51f7eb37c7936 cd5c13f35ad128b7e c4781a4657d72e7b6) p)) (ccc70c2f56c1f6475 e.1) (ccc70c2f56c1f6475 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

theorem c085f08fe0f916955 : Universal (edge c9a8cc99f2405e498) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9a8cc99f2405e498))).get ([c024b4528feea8dff, cc319a95541a0ecf3] : List (PortOrder.Rule (edge c9a8cc99f2405e498))).get 38 19 (by decide) (by decide) (by decide)

theorem cef9db1e72aa369d0 : Universal (edge c5c61ef66b576b492) 29 :=
  ScoreSeed.by_scores ([c24ebd780c4944fa2, c2227fe51b142e09a, c77795f774f68163c] : List (Rule (edge c5c61ef66b576b492))).get 29 13 14 (by decide) ccda677702de27eb5

theorem c8743dbc4ef3eb3d7 : Universal (edge ccd46adf14c424b91) 29 :=
  combine_pieces ccd46adf14c424b91 c5c61ef66b576b492 c3e2c7fa60d5aaeb4 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inr 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    29 6 (by exact @cef9db1e72aa369d0) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

def c636eeff67d62e421 : Rule (edge cf9b378b1c7d0723a) :=
  labelled_rule cf9b378b1c7d0723a ccd46adf14c424b91 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    29 0 (by exact @c8743dbc4ef3eb3d7) (by exact @c7227043c9b76d235) (by decide) (by decide)

noncomputable def ca9b4879f2de2108b : PortOrder.Rule (edge cf9b378b1c7d0723a) :=
  PortOrder.labelled cf9b378b1c7d0723a (PortOrder.four 0 8 10 1) (PortOrder.four 0 8 18 1) (PortOrder.four 0 19 18 11)
    (PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd5c13f35ad128b7e c4781a4657d72e7b6) (PortOrder.four_bounds c506505ea77394bb5 c0ac2352b3caf5ecb cd5c13f35ad128b7e c4781a4657d72e7b6 (by exact @c7227043c9b76d235) (by exact @ca55cf2462b51fe6b) (by exact @c90b7f1c144147572) (by exact @cd06fbaed28e3fe49))
    c1ea7a304b7d7aca5 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cf9b378b1c7d0723a.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c0ac2352b3caf5ecb cd5c13f35ad128b7e c4781a4657d72e7b6) p)) (c1ea7a304b7d7aca5 e.1) (c1ea7a304b7d7aca5 e.2)))=true by decide) e he))
    [(false,false), (true,false), (true,true), (false,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd40da255a33f3b97 : Universal (edge cf9b378b1c7d0723a) 40 :=
  PortOrder.by_crossing ([c636eeff67d62e421] : List (Rule (edge cf9b378b1c7d0723a))).get ([ca9b4879f2de2108b] : List (PortOrder.Rule (edge cf9b378b1c7d0723a))).get 40 20 (by decide) (by decide) (by decide)

theorem s104pruned (j e : ℕ) (small : 12+j<21) (enough : s104coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c23c26e447ae3a9fb) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c24328592dddf3a17 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c752caf55d6fa4446) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c48fb201542e99a12 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c2984bf550545157d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c514858d3d2ea89de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cde6515e823b8ed31) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ caaa6dadfcdc068ae (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9625adceb71b25ef) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c565bf87aed9999c1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c1dafef8dd948c0e5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4efce6a3164c1c0c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c4017aa5ef4e1c7e1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c101c4301e13bcf2f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf42a02fcbdc3b1c8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9a8cc99f2405e498 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c085f08fe0f916955) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf9b378b1c7d0723a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd40da255a33f3b97) (by omega)

theorem s104tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s104coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c353dd986b1952a4e))) (p:=2) (edge c23c26e447ae3a9fb) {1} 3 ⟨s104labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge c23c26e447ae3a9fb) {1} (by exact @c2cba6db3152f223d)
    (by omega) (by decide) (fun h => by exact @s104pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c1242f55c96a55a04 : Universal (edge cafaa86dda713236a) 17 :=
  combine_pieces cafaa86dda713236a cf46b7c17c8303269 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 6 (by exact @c5337aca44429aecf) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c9a7f3053a7608413 : Rule (edge c353dd986b1952a4e) :=
  labelled_rule c353dd986b1952a4e c506505ea77394bb5 cafaa86dda713236a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c1242f55c96a55a04) (by decide) (by decide)

theorem c8d7fece22d3390b4 : Universal (edge c353dd986b1952a4e) 29 :=
  ScoreSeed.by_scores ([cffa9622c79cd2cb0, c9a7f3053a7608413] : List (Rule (edge c353dd986b1952a4e))).get 29 12 16 (by decide) c7c6174096ff0cc49

theorem s104r0t0 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 0 0) 29 :=
  SingleCatalog.placed _ c353dd986b1952a4e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c8d7fece22d3390b4) (by decide)

theorem c67b218d090d00d24 : Universal (edge c19c58ec51f9c5966) 18 :=
  combine_pieces c19c58ec51f9c5966 c39df74e0fe85f246 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c4beb3202476f94e2) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c7c0637011dc37e5e : Rule (edge cfad84ccdea60962d) :=
  labelled_rule cfad84ccdea60962d c506505ea77394bb5 c19c58ec51f9c5966 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c67b218d090d00d24) (by decide) (by decide)

theorem c290187ad41a856af : Universal (edge cfad84ccdea60962d) 31 :=
  ScoreSeed.by_scores ([c42fe05ea40df63dc, c7c0637011dc37e5e] : List (Rule (edge cfad84ccdea60962d))).get 31 13 17 (by decide) cf551b32395c389c2

theorem s104r1t0 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 1 0) 31 :=
  SingleCatalog.placed _ cfad84ccdea60962d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c290187ad41a856af) (by decide)

theorem c4cc6babb93bb65be : Universal (edge cbc8dd513be53e9ad) 19 :=
  combine_pieces cbc8dd513be53e9ad c76d190413aca9a2b c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 6 (by exact @cae35d53662227eab) (by exact @c066a270a282d42d0) (by decide) (by decide)

def ce0deb6290ea7a3e2 : Rule (edge c8e6e14364be6a688) :=
  labelled_rule c8e6e14364be6a688 c506505ea77394bb5 cbc8dd513be53e9ad ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c4cc6babb93bb65be) (by decide) (by decide)

theorem cacb8e37f52ddd51a : Universal (edge c8e6e14364be6a688) 33 :=
  ScoreSeed.by_scores ([ca97b98dee418c3f4, ce0deb6290ea7a3e2] : List (Rule (edge c8e6e14364be6a688))).get 33 14 18 (by decide) c9b69d1178e00c85d

theorem s104r2t0 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c8e6e14364be6a688 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cacb8e37f52ddd51a) (by decide)

theorem c96f2d0071dede45e : Universal (edge c2eef1e43bc3d8817) 21 :=
  combine_pieces c2eef1e43bc3d8817 c1cc88ec601289579 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @c3cd1fd2543e47c9c) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c5f643a130d07815c : Rule (edge c8ca2af42948029d5) :=
  labelled_rule c8ca2af42948029d5 c506505ea77394bb5 c2eef1e43bc3d8817 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c96f2d0071dede45e) (by decide) (by decide)

theorem c7b23a041814519a9 : Universal (edge c8ca2af42948029d5) 35 :=
  ScoreSeed.by_scores ([cfc4f02ff238d5241, c5f643a130d07815c] : List (Rule (edge c8ca2af42948029d5))).get 35 15 20 (by decide) cee34adef838cb3d6

theorem s104r3t0 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 3 0) 35 :=
  SingleCatalog.placed _ c8ca2af42948029d5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c7b23a041814519a9) (by decide)

theorem c52f6cca61ebbafb9 : Universal (edge c2c154d1c8dd9e25d) 23 :=
  by_window ([cd45f13c7e08e6054, c315b8b596ada160d] : List (Rule (edge c2c154d1c8dd9e25d))).get 23 9 0 (by decide) (by decide)

theorem c3ad424dfd7467656 : Universal (edge c83fb6b0283bfacb0) 23 :=
  combine_pieces c83fb6b0283bfacb0 c2c154d1c8dd9e25d c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c52f6cca61ebbafb9) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cc3312f1d91e301c6 : Rule (edge c1954baa44a2837a8) :=
  labelled_rule c1954baa44a2837a8 c506505ea77394bb5 c83fb6b0283bfacb0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c3ad424dfd7467656) (by decide) (by decide)

theorem cc5c44e6b725c2209 : Universal (edge c1954baa44a2837a8) 38 :=
  ScoreSeed.by_scores ([c2df86648bcfb595d, cc3312f1d91e301c6] : List (Rule (edge c1954baa44a2837a8))).get 38 17 22 (by decide) ccc501b1da0edcc4c

theorem s104r4t0 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 4 0) 38 :=
  SingleCatalog.placed _ c1954baa44a2837a8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc5c44e6b725c2209) (by decide)

theorem ca3a130a3bf8b3392 : Universal (edge c8c249bc23dba19d9) 18 :=
  by_window ([c420f73cc4f767976, cdeb27d58921056e9] : List (Rule (edge c8c249bc23dba19d9))).get 18 9 0 (by decide) (by decide)

theorem cff2086ee4fe93462 : Universal (edge cad31cb73cc87b130) 18 :=
  combine_pieces cad31cb73cc87b130 c8c249bc23dba19d9 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @ca3a130a3bf8b3392) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cb7247462f2cab382 : Rule (edge c6d75e09cc569ae0d) :=
  labelled_rule c6d75e09cc569ae0d c506505ea77394bb5 cad31cb73cc87b130 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cff2086ee4fe93462) (by decide) (by decide)

theorem caef18e0cdcada20d : Universal (edge c6d75e09cc569ae0d) 31 :=
  ScoreSeed.by_scores ([c7e585907cdbc7df4, cb7247462f2cab382] : List (Rule (edge c6d75e09cc569ae0d))).get 31 13 17 (by decide) ca24a20ebe9175e35

theorem s104r0t1 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 0 1) 31 :=
  SingleCatalog.placed _ c6d75e09cc569ae0d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @caef18e0cdcada20d) (by decide)

theorem cd127cebaf8601f0e : Universal (edge c62691fb7cfff4c09) 18 :=
  by_window ([c25428ffb19ec13fb, cc365f1f46cf4e1e2] : List (Rule (edge c62691fb7cfff4c09))).get 18 9 0 (by decide) (by decide)

theorem c75f05fb8522c4927 : Universal (edge c5ff89926486e4f1a) 19 :=
  combine_pieces c5ff89926486e4f1a c62691fb7cfff4c09 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @cd127cebaf8601f0e) (by exact @c066a270a282d42d0) (by decide) (by decide)

def cd0f16ec9aca742b6 : Rule (edge c49b623fbd58a9c73) :=
  labelled_rule c49b623fbd58a9c73 c506505ea77394bb5 c5ff89926486e4f1a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c75f05fb8522c4927) (by decide) (by decide)

theorem c8093324abc928afa : Universal (edge c49b623fbd58a9c73) 33 :=
  ScoreSeed.by_scores ([c24b6915024955628, cd0f16ec9aca742b6] : List (Rule (edge c49b623fbd58a9c73))).get 33 14 18 (by decide) c74368ef2e8b751ef

theorem s104r1t1 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 1 1) 33 :=
  SingleCatalog.placed _ c49b623fbd58a9c73 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c8093324abc928afa) (by decide)

theorem c440a5a4c48e686d5 : Universal (edge c63bba2ab24c27fa2) 20 :=
  by_window ([c2ef2c26729c7a80d, c08487124d700171a] : List (Rule (edge c63bba2ab24c27fa2))).get 20 9 0 (by decide) (by decide)

theorem c458d57b625bd4fc8 : Universal (edge c6d81115360f560b3) 20 :=
  combine_pieces c6d81115360f560b3 c63bba2ab24c27fa2 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c440a5a4c48e686d5) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c997a36ec8e2e19ef : Rule (edge c3306cf94075b5ad1) :=
  labelled_rule c3306cf94075b5ad1 c506505ea77394bb5 c6d81115360f560b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c458d57b625bd4fc8) (by decide) (by decide)

theorem c9bc1b9251cfcd6ed : Universal (edge c3306cf94075b5ad1) 35 :=
  ScoreSeed.by_scores ([c21454d57d78c7815, c997a36ec8e2e19ef] : List (Rule (edge c3306cf94075b5ad1))).get 35 15 19 (by decide) c40426d8737fdc10b

theorem s104r2t1 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 2 1) 35 :=
  SingleCatalog.placed _ c3306cf94075b5ad1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c9bc1b9251cfcd6ed) (by decide)

theorem c8b898911899296b5 : Universal (edge c42d07ade6e9c2266) 22 :=
  by_window ([cf937a66637cebbf9, cc4acac456f6a3488] : List (Rule (edge c42d07ade6e9c2266))).get 22 9 0 (by decide) (by decide)

theorem c51f6669b2a0a5e8c : Universal (edge cc9a609adce6e69dd) 22 :=
  combine_pieces cc9a609adce6e69dd c42d07ade6e9c2266 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c8b898911899296b5) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c1f26a353f539d0d7 : Rule (edge cb4ff5f49a4ae409b) :=
  labelled_rule cb4ff5f49a4ae409b c506505ea77394bb5 cc9a609adce6e69dd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c51f6669b2a0a5e8c) (by decide) (by decide)

theorem ca756813e05db2d05 : Universal (edge cb4ff5f49a4ae409b) 37 :=
  ScoreSeed.by_scores ([c044d7f2451c0860f, c1f26a353f539d0d7] : List (Rule (edge cb4ff5f49a4ae409b))).get 37 16 21 (by decide) c26407a4e51bb4c83

theorem s104r3t1 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 3 1) 37 :=
  SingleCatalog.placed _ cb4ff5f49a4ae409b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ca756813e05db2d05) (by decide)

def cdf85e894d968fb21 : Rule (edge c35aec2e1c70c2b6b) :=
  labelled_rule c35aec2e1c70c2b6b cdfd05e15f387d14f c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 3 (by exact @c17d4da874ca28e62) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c3423d7f3094e9fb1 : Universal (edge c35aec2e1c70c2b6b) 18 :=
  by_window ([cdf85e894d968fb21, cb4735b2001a26668] : List (Rule (edge c35aec2e1c70c2b6b))).get 18 9 0 (by decide) (by decide)

theorem c98d7be9df9e08cb1 : Universal (edge c9426b5a4c441c6c1) 19 :=
  combine_pieces c9426b5a4c441c6c1 c35aec2e1c70c2b6b c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c3423d7f3094e9fb1) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c96b442eccd56d181 : Rule (edge c194df2743b311738) :=
  labelled_rule c194df2743b311738 c506505ea77394bb5 c9426b5a4c441c6c1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c98d7be9df9e08cb1) (by decide) (by decide)

theorem c3024bf583b3d1a10 : Universal (edge c194df2743b311738) 33 :=
  ScoreSeed.by_scores ([c24970c5deb2c4ccc, c96b442eccd56d181] : List (Rule (edge c194df2743b311738))).get 33 14 18 (by decide) c72a901e823fe39d5

theorem s104r0t2 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 0 2) 33 :=
  SingleCatalog.placed _ c194df2743b311738 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c3024bf583b3d1a10) (by decide)

def ce0379ded5edd4328 : Rule (edge cb7c7085483a8326a) :=
  labelled_rule cb7c7085483a8326a cdfd05e15f387d14f c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inl 3)]).get
    9 4 (by exact @c17d4da874ca28e62) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c01e8c6a7997d4d1b : Universal (edge cb7c7085483a8326a) 19 :=
  by_window ([ce0379ded5edd4328, c7c25219e1f7ed33e] : List (Rule (edge cb7c7085483a8326a))).get 19 9 0 (by decide) (by decide)

theorem c8a53977fb431f9b8 : Universal (edge ca95681e3e21c2a53) 20 :=
  combine_pieces ca95681e3e21c2a53 cb7c7085483a8326a c39922b1b82fd3bdd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inr 3, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    19 6 (by exact @c01e8c6a7997d4d1b) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c4c4df93af34f7874 : Rule (edge c783d251e27b01a5e) :=
  labelled_rule c783d251e27b01a5e c506505ea77394bb5 ca95681e3e21c2a53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8a53977fb431f9b8) (by decide) (by decide)

theorem c416eb294391dc46f : Universal (edge c783d251e27b01a5e) 35 :=
  ScoreSeed.by_scores ([c8cffc21d87ddc79f, c4c4df93af34f7874] : List (Rule (edge c783d251e27b01a5e))).get 35 15 19 (by decide) c4a3534969b7303f2

theorem s104r1t2 : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false 1 2) 35 :=
  SingleCatalog.placed _ c783d251e27b01a5e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c416eb294391dc46f) (by decide)

theorem s104proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false r t)
    (29+2*r+2*t+s104cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c353dd986b1952a4e) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s104cost r t)
  unfold s104cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s104r1t2 R ht
  exact s104tail r t _ (by omega) (by omega) R ht

noncomputable def s104 : SingleCatalog.Site :=
  ⟨"c16-327277337",c353dd986b1952a4e,2,false,s104cost,1,s104cap,fun r t => by exact @s104proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

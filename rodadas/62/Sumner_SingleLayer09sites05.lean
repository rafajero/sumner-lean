import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x13
import Sumner_SingleLayer00x14
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x08
import Sumner_SingleLayer04x09
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x04
import Sumner_SingleLayer05x05
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x04
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s25proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true r t)
    (29+2*r+2*t+s25cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ca925825b7c928a1f) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s25cost r t)
  unfold s25cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s25r1t2 R ht
  exact s25tail r t _ (by omega) (by omega) R ht

noncomputable def s25 : SingleCatalog.Site :=
  ⟨"c16-028564949",ca925825b7c928a1f,6,true,s25cost,0,s25cap,fun r t => by exact @s25proved r t⟩

theorem s60tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s60coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c4f2e55b7a784c25f)) (p:=9) (edge c0c0bdf5b0ff89431) {0} 3 ⟨s60labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c0c0bdf5b0ff89431) {0} (by exact @c3853a01911ff3775)
    (by omega) (by decide) (fun h => by exact @s60pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c6786db574463898b : Universal (edge c597bccebe0e039d6) 24 :=
  combine_pieces c597bccebe0e039d6 c14744918a1aa22a1 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 4 (by exact @cbfaf8a05951cc262) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c0f6f13cc5270efa7 : Rule (edge c351dbf15eb2370a5) :=
  labelled_rule c351dbf15eb2370a5 c506505ea77394bb5 c597bccebe0e039d6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c6786db574463898b) (by decide) (by decide)

theorem c48a12bbdf453f68f : Universal (edge c351dbf15eb2370a5) 33 :=
  ScoreSeed.by_scores ([c73229b526ee073c6, c0f6f13cc5270efa7, cf299a84c57d8b0d6] : List (Rule (edge c351dbf15eb2370a5))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c351dbf15eb2370a5) (E:=edge c4ab97407f2b5bf5f) (by decide) cfcc49a2c40ca5492 (by decide))

theorem s60r2t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 2 0) 33 :=
  SingleCatalog.placed _ c351dbf15eb2370a5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c48a12bbdf453f68f) (by decide)

theorem ce769ee046537d049 : Universal (edge ca9b7a935c828b62f) 26 :=
  combine_pieces ca9b7a935c828b62f c138fb6c82ec67adf ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 4 (by exact @cff3d5d883a670d8b) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def ca65f05dc8d3c75d5 : Rule (edge c9f9a5f511a90b8ae) :=
  labelled_rule c9f9a5f511a90b8ae c506505ea77394bb5 ca9b7a935c828b62f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ce769ee046537d049) (by decide) (by decide)

theorem cbb6dd3850f7a84da : Universal (edge c9f9a5f511a90b8ae) 35 :=
  ScoreSeed.by_scores ([c1120417c7bda8833, ca65f05dc8d3c75d5, c05db7c0a19171b7d] : List (Rule (edge c9f9a5f511a90b8ae))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c9f9a5f511a90b8ae) (E:=edge c261ef798f2675bc6) (by decide) c2518f81ebe9511e1 (by decide))

theorem s60r3t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 3 0) 35 :=
  SingleCatalog.placed _ c9f9a5f511a90b8ae (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cbb6dd3850f7a84da) (by decide)

theorem c6fbd7884f91d646d : Universal (edge cbaf53b68b1c15915) 28 :=
  by_window ([c4124b955b86e2943, cdab1012759ef74d0] : List (Rule (edge cbaf53b68b1c15915))).get 28 0 14 (by decide) (by decide)

theorem cda32a7bfcf2f9a1d : Universal (edge c24c004abb2232a5b) 28 :=
  combine_pieces c24c004abb2232a5b cbaf53b68b1c15915 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 4 (by exact @c6fbd7884f91d646d) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c9373f6874b00aaaf : Rule (edge c7c15d4f70dcd273a) :=
  labelled_rule c7c15d4f70dcd273a c506505ea77394bb5 c24c004abb2232a5b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cda32a7bfcf2f9a1d) (by decide) (by decide)

theorem c5a021911350f8f24 : Universal (edge c7c15d4f70dcd273a) 37 :=
  ScoreSeed.by_scores ([c9067b905fce65812, c9373f6874b00aaaf, cb61b769d17d426f7] : List (Rule (edge c7c15d4f70dcd273a))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c7c15d4f70dcd273a) (E:=edge ce59e545e97fe43ac) (by decide) c2bac9c93e592df6d (by decide))

theorem s60r4t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 4 0) 37 :=
  SingleCatalog.placed _ c7c15d4f70dcd273a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5a021911350f8f24) (by decide)

theorem c915dbd9b2bf32f45 : Universal (edge c81be4dd09b65fd63) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c81be4dd09b65fd63))).get ([cee0c575a031fb2b4, c6a0c0ea77df01778, c073322160b16ef25] : List (PortOrder.Rule (edge c81be4dd09b65fd63))).get 39 19 (by decide) (by decide) (by decide)

theorem s60r4t1 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 4 1) 39 :=
  SingleCatalog.placed _ c81be4dd09b65fd63 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c915dbd9b2bf32f45) (by decide)

theorem s60proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true r t)
    (29+2*r+2*t+s60cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s60cost r t)
  unfold s60cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s60r0t3 R ht
  exact s60tail r t _ (by omega) (by omega) R ht

noncomputable def s60 : SingleCatalog.Site :=
  ⟨"c16-133639096",c4f2e55b7a784c25f,9,true,s60cost,1,s60cap,fun r t => by exact @s60proved r t⟩

theorem s113tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s113coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd13cf47032ea45a0)) (p:=8) (edge c7227072d43cd1b54) {0} 3 ⟨s113labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c7227072d43cd1b54) {0} (by exact @cc3ccc5233f850896)
    (by omega) (by decide) (fun h => by exact @s113pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c7cf0f8f9d2664b25 : Rule (edge cfcbf8117d7bedfbd) :=
  labelled_rule cfcbf8117d7bedfbd c506505ea77394bb5 cfa603239dbae3dcb ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cc93237671178a3f8) (by decide) (by decide)

theorem c83bcde436a4714f0 : Universal (edge cfcbf8117d7bedfbd) 20 :=
  by_window ([ce241588d3a7b95ec, c7cf0f8f9d2664b25, c8d3425717c4b5aed] : List (Rule (edge cfcbf8117d7bedfbd))).get 20 0 10 (by decide) (by decide)

theorem ce99dc2622ff91712 : Universal (edge c60f4eb71756fa6ed) 20 :=
  combine_pieces c60f4eb71756fa6ed cfcbf8117d7bedfbd ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @c83bcde436a4714f0) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c506b8fca1c2efbc8 : Rule (edge c682f1facea390afc) :=
  labelled_rule c682f1facea390afc c506505ea77394bb5 c60f4eb71756fa6ed ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce99dc2622ff91712) (by decide) (by decide)

theorem c8d65dea0016ec4e2 : Universal (edge c682f1facea390afc) 31 :=
  ScoreSeed.by_scores ([ced6507c347cb099d, c506b8fca1c2efbc8] : List (Rule (edge c682f1facea390afc))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c682f1facea390afc) (E:=edge c8f502437ea5043b7) (by decide) c5c96d91377dca0bb (by decide))

theorem s113r1t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c682f1facea390afc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8d65dea0016ec4e2) (by decide)

theorem c3871c4e7e5aaa626 : Universal (edge c51e4f83ee9d2720e) 18 :=
  combine_pieces c51e4f83ee9d2720e c634242b3904eae3c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 1 (by exact @c3dc91a2b3057325e) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce68d070f3e563779 : Rule (edge c1f681984e603a59a) :=
  labelled_rule c1f681984e603a59a c506505ea77394bb5 c51e4f83ee9d2720e ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c3871c4e7e5aaa626) (by decide) (by decide)

theorem cc334b863ac92e81e : Universal (edge c1f681984e603a59a) 21 :=
  by_window ([cb98c8b9ecabff0f5, ce68d070f3e563779, c0476cbde0a0cce9d] : List (Rule (edge c1f681984e603a59a))).get 21 0 10 (by decide) (by decide)

theorem ccc6cc4c6748619ba : Universal (edge ce0048563e9d9dc7c) 21 :=
  combine_pieces ce0048563e9d9dc7c c1f681984e603a59a ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @cc334b863ac92e81e) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c846e67e4904250fa : Rule (edge c046b958ad6df0052) :=
  labelled_rule c046b958ad6df0052 c506505ea77394bb5 ce0048563e9d9dc7c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @ccc6cc4c6748619ba) (by decide) (by decide)

theorem c088d352e70096aa0 : Universal (edge c046b958ad6df0052) 33 :=
  ScoreSeed.by_scores ([cfb067fe14d75e720, c846e67e4904250fa, c914ecee5e28d6aeb] : List (Rule (edge c046b958ad6df0052))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c046b958ad6df0052) (E:=edge c75dec62a62079af7) (by decide) cbaf3d3c980257880 (by decide))

theorem s113r2t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 2 0) 33 :=
  SingleCatalog.placed _ c046b958ad6df0052 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c088d352e70096aa0) (by decide)

theorem c4970a75e2fd00376 : Universal (edge c8e68ed9119e87ad8) 20 :=
  combine_pieces c8e68ed9119e87ad8 c35fc58f858625656 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 1 (by exact @c87ebdfad9f18e15c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cde77ba4a8d308ea6 : Rule (edge cf98c584b900b70e7) :=
  labelled_rule cf98c584b900b70e7 c506505ea77394bb5 c8e68ed9119e87ad8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c4970a75e2fd00376) (by decide) (by decide)

theorem cfce8505e0d530717 : Universal (edge cf98c584b900b70e7) 22 :=
  by_window ([c7d766bab25a36732, c74c682fa7e80c5ce, cde77ba4a8d308ea6, c86a5765d15f6a739] : List (Rule (edge cf98c584b900b70e7))).get 22 0 10 (by decide) (by decide)

theorem c4cdc72999b75c4cc : Universal (edge c7b30b6f1d960f429) 22 :=
  combine_pieces c7b30b6f1d960f429 cf98c584b900b70e7 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 4 (by exact @cfce8505e0d530717) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c826bcac7dd678f6d : Rule (edge ce2683d0fda22d0f7) :=
  labelled_rule ce2683d0fda22d0f7 c506505ea77394bb5 c7b30b6f1d960f429 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c4cdc72999b75c4cc) (by decide) (by decide)

theorem c1c09193477f1f2d0 : Universal (edge ce2683d0fda22d0f7) 35 :=
  ScoreSeed.by_scores ([c14064dfe2c063424, c826bcac7dd678f6d, cb963f3cdf6a3b939] : List (Rule (edge ce2683d0fda22d0f7))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge ce2683d0fda22d0f7) (E:=edge cdfdccea90d3d09cc) (by decide) c3e8c464589f47a22 (by decide))

theorem s113r3t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 3 0) 35 :=
  SingleCatalog.placed _ ce2683d0fda22d0f7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1c09193477f1f2d0) (by decide)

theorem c7f67f2aedc5938ce : Universal (edge c1dcf4545b5c33f4e) 25 :=
  by_window ([c8c3d0689dcfb0794, cfda1bec075b46241] : List (Rule (edge c1dcf4545b5c33f4e))).get 25 3 10 (by decide) (by decide)

theorem c7d1a252b4f256e19 : Universal (edge cb9c31a08474b5f79) 25 :=
  combine_pieces cb9c31a08474b5f79 c1dcf4545b5c33f4e ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c7f67f2aedc5938ce) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cc4c8f24feaa42365 : Rule (edge ccbddc4dba8d01723) :=
  labelled_rule ccbddc4dba8d01723 c506505ea77394bb5 cb9c31a08474b5f79 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c7d1a252b4f256e19) (by decide) (by decide)

theorem c057c36c8a9bc6f4d : Universal (edge ccbddc4dba8d01723) 37 :=
  ScoreSeed.by_scores ([c6624ee71abdfcf63, cc4c8f24feaa42365, c51810f48bad84355] : List (Rule (edge ccbddc4dba8d01723))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge ccbddc4dba8d01723) (E:=edge cfdf1784ec477af60) (by decide) c2416ea48dcaa9980 (by decide))

theorem s113r4t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true 4 0) 37 :=
  SingleCatalog.placed _ ccbddc4dba8d01723 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c057c36c8a9bc6f4d) (by decide)

theorem s113proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true r t)
    (29+2*r+2*t+s113cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd13cf47032ea45a0) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s113cost r t)
  unfold s113cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s113r0t2 R ht
  exact s113tail r t _ (by omega) (by omega) R ht

noncomputable def s113 : SingleCatalog.Site :=
  ⟨"c16-328613552",cd13cf47032ea45a0,8,true,s113cost,1,s113cap,fun r t => by exact @s113proved r t⟩

theorem s114tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s114coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd13cf47032ea45a0)) (p:=12) (edge c7227072d43cd1b54) {0} 3 ⟨s114labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c7227072d43cd1b54) {0} (by exact @cc3ccc5233f850896)
    (by omega) (by decide) (fun h => by exact @s114pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s114r1t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c682f1facea390afc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8d65dea0016ec4e2) (by decide)

theorem s114r2t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c046b958ad6df0052 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c088d352e70096aa0) (by decide)

theorem s114r3t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ce2683d0fda22d0f7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1c09193477f1f2d0) (by decide)

theorem s114r4t0 : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true 4 0) 37 :=
  SingleCatalog.placed _ ccbddc4dba8d01723 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c057c36c8a9bc6f4d) (by decide)

theorem s114proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true r t)
    (29+2*r+2*t+s114cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd13cf47032ea45a0) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s114cost r t)
  unfold s114cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s114r0t2 R ht
  exact s114tail r t _ (by omega) (by omega) R ht

noncomputable def s114 : SingleCatalog.Site :=
  ⟨"c16-328613552",cd13cf47032ea45a0,12,true,s114cost,1,s114cap,fun r t => by exact @s114proved r t⟩

theorem c7fba49860e561cda : Universal (edge cc7bc9207f47ab7df) 24 :=
  LeafCertificates.relabel cc7bc9207f47ab7df c0b26b12677e77dd0 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @ce2955aa520e732b5) (by decide)

theorem s119pruned (j e : ℕ) (small : 12+j<20) (enough : s119coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4ada01250e64a010) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc7bc9207f47ab7df (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7fba49860e561cda) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb4376c14f28d4ac9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1122ac9f22a43744) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c61ae6629c09b00d6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cb54ed2fcc12444d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6a1b9a36ef085ae1 (Sum.elim (Option.elim · 8 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]).get) ([9, 10, 11]).get) false (by decide) (by decide) (by exact @cc75706d8c04cd9ea) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca44bb3fcce5e5ba2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c94d401075259f23c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8ef3a1cf5abedb0d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c404593d64ecd9907) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1b3b8d20b8ded873 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c5a0002a01d211de9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca1d4869f5545b1b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb0693a855290d2e8) (by omega)

theorem s119tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s119coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6c6fa84e83e4328a)) (p:=8) (edge c4ada01250e64a010) {0} 3 ⟨s119labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c4ada01250e64a010) {0} (by exact @cf5e1cd769f34b877)
    (by omega) (by decide) (fun h => by exact @s119pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def ccd32d4e0b438a6d6 : Rule (edge c57b7e2882df02eaf) :=
  labelled_rule c57b7e2882df02eaf c506505ea77394bb5 cc9998e00889b84bd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c324dcfa0114f2df1) (by decide) (by decide)

theorem c50b701c49892e9c0 : Universal (edge c57b7e2882df02eaf) 19 :=
  PortOrder.by_crossing ([cacbe65d6bc887ed6, c846cad62c012e752, ccd32d4e0b438a6d6] : List (Rule (edge c57b7e2882df02eaf))).get ([cb240f62f71dc7f1b] : List (PortOrder.Rule (edge c57b7e2882df02eaf))).get 19 9 (by decide) (by decide) (by decide)

theorem ce02b98251920069e : Universal (edge c443641aef531917a) 19 :=
  combine_pieces c443641aef531917a c57b7e2882df02eaf c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    19 1 (by exact @c50b701c49892e9c0) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c9d6f3f9067d88bcb : Rule (edge c519182e707a470ef) :=
  labelled_rule c519182e707a470ef c506505ea77394bb5 c443641aef531917a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce02b98251920069e) (by decide) (by decide)

theorem c0bca6f6737708020 : Universal (edge c519182e707a470ef) 22 :=
  ScoreSeed.by_scores ([cb6f2daedb806672d, c0c721b2a3b0c9358, c9d6f3f9067d88bcb] : List (Rule (edge c519182e707a470ef))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge c519182e707a470ef) (E:=edge c2e06aacb4c01331b) (by decide) cf5a713ccaa9fba14 (by decide))

theorem cf22520a4d00b6f2b : Universal (edge cbf032e473b1397c0) 22 :=
  combine_pieces cbf032e473b1397c0 c519182e707a470ef c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @c0bca6f6737708020) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cb292d0d9da7e8e63 : Rule (edge c6c6fa84e83e4328a) :=
  labelled_rule c6c6fa84e83e4328a c506505ea77394bb5 cbf032e473b1397c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf22520a4d00b6f2b) (by decide) (by decide)

theorem cd0ffd485a30bb5b5 : Universal (edge c881e26d4c349a374) 16 :=
  combine_pieces c881e26d4c349a374 cc9998e00889b84bd c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 1 (by exact @c324dcfa0114f2df1) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c34684da4a67b428e : Rule (edge c563b6293e9a8703b) :=
  labelled_rule c563b6293e9a8703b c506505ea77394bb5 c881e26d4c349a374 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd0ffd485a30bb5b5) (by decide) (by decide)

theorem cc190bcb8d90635fd : Universal (edge c563b6293e9a8703b) 20 :=
  by_window ([c64ad413b843ac628, c34684da4a67b428e] : List (Rule (edge c563b6293e9a8703b))).get 20 0 10 (by decide) (by decide)

def c8a08fb3862a40ef5 : Rule (edge c6c6fa84e83e4328a) :=
  labelled_rule c6c6fa84e83e4328a c6908af8c87dfe9b6 c563b6293e9a8703b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @cc190bcb8d90635fd) (by decide) (by decide)

theorem c4ca6fc59001fb954 : Universal (edge c6c6fa84e83e4328a) 29 :=
  ScoreSeed.by_scores ([c2c1bec48d5678a09, cb292d0d9da7e8e63, c8a08fb3862a40ef5] : List (Rule (edge c6c6fa84e83e4328a))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c6c6fa84e83e4328a) (E:=edge c9e2d28d2927695a1) (by decide) c891ed2fc9083dd71 (by decide))

theorem s119r0t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 0 0) 29 :=
  SingleCatalog.placed _ c6c6fa84e83e4328a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4ca6fc59001fb954) (by decide)

def c18236cfaeb013570 : Rule (edge cd8f6dd0342e57260) :=
  labelled_rule cd8f6dd0342e57260 c6908af8c87dfe9b6 cfcbf8117d7bedfbd ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c83bcde436a4714f0) (by decide) (by decide)

def cf7cf9e9536189288 : Rule (edge c9207c3adb975132f) :=
  labelled_rule c9207c3adb975132f c506505ea77394bb5 cfcbf8117d7bedfbd ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c83bcde436a4714f0) (by decide) (by decide)

theorem c5bd8afbbacbac1c1 : Universal (edge c9207c3adb975132f) 24 :=
  by_window ([cc342f38c36f3aa58, cf7cf9e9536189288] : List (Rule (edge c9207c3adb975132f))).get 24 0 12 (by decide) (by decide)

theorem c9c8ae96903f5293e : Universal (edge cd909b83978cdc5de) 24 :=
  combine_pieces cd909b83978cdc5de c9207c3adb975132f c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c5bd8afbbacbac1c1) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c83a4ad0f8c48510f : Rule (edge cd8f6dd0342e57260) :=
  labelled_rule cd8f6dd0342e57260 c506505ea77394bb5 cd909b83978cdc5de ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c9c8ae96903f5293e) (by decide) (by decide)

theorem cd7dfd89ea58251ab : Universal (edge cd8f6dd0342e57260) 31 :=
  ScoreSeed.by_scores ([ca3120114cf6421b4, c18236cfaeb013570, c83a4ad0f8c48510f] : List (Rule (edge cd8f6dd0342e57260))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge cd8f6dd0342e57260) (E:=edge c7a094afc25318d41) (by decide) cf9dace2bf031709b (by decide))

theorem s119r1t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 1 0) 31 :=
  SingleCatalog.placed _ cd8f6dd0342e57260 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cd7dfd89ea58251ab) (by decide)

def cf9b85881a65bac1c : Rule (edge c817bbf84776d93af) :=
  labelled_rule c817bbf84776d93af c506505ea77394bb5 c1f681984e603a59a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc334b863ac92e81e) (by decide) (by decide)

def c3c84ca9cc1cbe99b : Rule (edge c817bbf84776d93af) :=
  labelled_rule c817bbf84776d93af c1fbf6d32ad0cb882 c634242b3904eae3c ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cb9ea8b28f7e03af2) (by exact @c3dc91a2b3057325e) (by decide) (by decide)

theorem c4144fdcbeb1737c9 : Universal (edge c817bbf84776d93af) 24 :=
  by_window ([c6a4bab0d20a5f097, cf9b85881a65bac1c, c3c84ca9cc1cbe99b] : List (Rule (edge c817bbf84776d93af))).get 24 0 12 (by decide) (by decide)

theorem c2a84132ea61b92f5 : Universal (edge c4b28cbc032016bb7) 24 :=
  combine_pieces c4b28cbc032016bb7 c817bbf84776d93af c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @c4144fdcbeb1737c9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cdaa21783f5cbf599 : Rule (edge cadb4365fd9133e32) :=
  labelled_rule cadb4365fd9133e32 c506505ea77394bb5 c4b28cbc032016bb7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c2a84132ea61b92f5) (by decide) (by decide)

def cc26d487fa3c5d936 : Rule (edge cadb4365fd9133e32) :=
  labelled_rule cadb4365fd9133e32 c23c160a343dda29e c4ada01250e64a010 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cf5e1cd769f34b877) (by decide) (by decide)

theorem c95e5ddab6f381b1b : Universal (edge cadb4365fd9133e32) 33 :=
  ScoreSeed.by_scores ([cef2be09ab41efe8a, cdaa21783f5cbf599, cc26d487fa3c5d936] : List (Rule (edge cadb4365fd9133e32))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge cadb4365fd9133e32) (E:=edge cabedb23f6b5dd3f9) (by decide) c8ab53fa54c986210 (by decide))

theorem s119r2t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cadb4365fd9133e32 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c95e5ddab6f381b1b) (by decide)

def c170f399d492dfe81 : Rule (edge ccf714b9300b78dbc) :=
  labelled_rule ccf714b9300b78dbc c506505ea77394bb5 cf98c584b900b70e7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cfce8505e0d530717) (by decide) (by decide)

def c0db19fc0bb4caf61 : Rule (edge ccf714b9300b78dbc) :=
  labelled_rule ccf714b9300b78dbc c1fbf6d32ad0cb882 c35fc58f858625656 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 20 (by exact @cb9ea8b28f7e03af2) (by exact @c87ebdfad9f18e15c) (by decide) (by decide)

theorem c01572de7b9768ab6 : Universal (edge ccf714b9300b78dbc) 24 :=
  by_window ([cf584125f6de64198, cb38ab2be4c3d64fd, c170f399d492dfe81, c0db19fc0bb4caf61] : List (Rule (edge ccf714b9300b78dbc))).get 24 0 12 (by decide) (by decide)

theorem c4bff3489b85d12e2 : Universal (edge c911b6c39e10908f0) 24 :=
  combine_pieces c911b6c39e10908f0 ccf714b9300b78dbc c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @c01572de7b9768ab6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c04a6df9acf10fea0 : Rule (edge cfaf14cdfc904dffc) :=
  labelled_rule cfaf14cdfc904dffc c506505ea77394bb5 c911b6c39e10908f0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c4bff3489b85d12e2) (by decide) (by decide)

def cc0b454404e696d1f : Rule (edge cfaf14cdfc904dffc) :=
  labelled_rule cfaf14cdfc904dffc c610b7f39ce6e06a1 c4ada01250e64a010 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @cf5e1cd769f34b877) (by decide) (by decide)

theorem cd6d5e7a838a6c436 : Universal (edge cfaf14cdfc904dffc) 35 :=
  ScoreSeed.by_scores ([c4becf29ef83a318b, c04a6df9acf10fea0, cc0b454404e696d1f] : List (Rule (edge cfaf14cdfc904dffc))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge cfaf14cdfc904dffc) (E:=edge cdf58e140b0ab5cc1) (by decide) c910f1f8759e1f353 (by decide))

theorem s119r3t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 3 0) 35 :=
  SingleCatalog.placed _ cfaf14cdfc904dffc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cd6d5e7a838a6c436) (by decide)

def c5dbf9b4ff6943e53 : Rule (edge c7f63ee3511c0d05d) :=
  labelled_rule c7f63ee3511c0d05d c506505ea77394bb5 c6bccbbe8aca69713 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c75cbde9a3caa38a1) (by decide) (by decide)

theorem c22dc3b88979e1d37 : Universal (edge c7f63ee3511c0d05d) 16 :=
  ScoreSeed.by_scores ([c83023dc07fdcf949, c1a7586e84e5b185d, c5dbf9b4ff6943e53, cd8be6e5aea3c7e39] : List (Rule (edge c7f63ee3511c0d05d))).get 16 6 8 (by decide) (PortOrder.turn_middle (D:=edge c7f63ee3511c0d05d) (E:=edge c19174d069f03833c) (by decide) cc4ce301e9035adc8 (by decide))

def cf8c9042f355462cd : Rule (edge c60b8522e4c95e106) :=
  labelled_rule c60b8522e4c95e106 c506505ea77394bb5 c7f63ee3511c0d05d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c22dc3b88979e1d37) (by decide) (by decide)

theorem c55218c2a2b1a5bc6 : Universal (edge c60b8522e4c95e106) 19 :=
  ScoreSeed.by_scores ([c4073fadb16fc7ab2, c18656844171d92b5, cf8c9042f355462cd] : List (Rule (edge c60b8522e4c95e106))).get 19 8 9 (by decide) cc593a3a1166e534d

theorem ca81a275a7d4c9dea : Universal (edge cda4846491e4cfa51) 19 :=
  combine_pieces cda4846491e4cfa51 c60b8522e4c95e106 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 1 (by exact @c55218c2a2b1a5bc6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c2605786f559828de : Rule (edge cfc6df46976b11492) :=
  labelled_rule cfc6df46976b11492 c506505ea77394bb5 cda4846491e4cfa51 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ca81a275a7d4c9dea) (by decide) (by decide)

theorem c9d0275cb2262c3bb : Universal (edge cfc6df46976b11492) 22 :=
  ScoreSeed.by_scores ([cfe076fd795c41ffa, c8ea414d214364b78, c2605786f559828de] : List (Rule (edge cfc6df46976b11492))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge cfc6df46976b11492) (E:=edge c93654278c266bae6) (by decide) c37e493c219921cec (by decide))

theorem cb3813faf45ad8ee1 : Universal (edge c319bdc7d90b50f24) 22 :=
  combine_pieces c319bdc7d90b50f24 cfc6df46976b11492 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 2 (by exact @c9d0275cb2262c3bb) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c472541cc211d714b : Rule (edge c08edbf73b2c6f117) :=
  labelled_rule c08edbf73b2c6f117 c506505ea77394bb5 c319bdc7d90b50f24 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb3813faf45ad8ee1) (by decide) (by decide)

theorem c73464b7ee495776a : Universal (edge ca53ca714b815cc57) 17 :=
  combine_pieces ca53ca714b815cc57 c26f56f51a2781e48 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 1 (by exact @c3beb86735f4c31b1) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c75ee645ccbfb6403 : Rule (edge cd9717465ff04a1d8) :=
  labelled_rule cd9717465ff04a1d8 c506505ea77394bb5 ca53ca714b815cc57 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c73464b7ee495776a) (by decide) (by decide)

theorem c431e3a486507aecd : Universal (edge cd9717465ff04a1d8) 20 :=
  by_window ([c2dff7459e0825df4, c75ee645ccbfb6403] : List (Rule (edge cd9717465ff04a1d8))).get 20 0 10 (by decide) (by decide)

def cc4bf4e8236fb0318 : Rule (edge c08edbf73b2c6f117) :=
  labelled_rule c08edbf73b2c6f117 c6908af8c87dfe9b6 cd9717465ff04a1d8 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c431e3a486507aecd) (by decide) (by decide)

theorem c556078681e081a40 : Universal (edge c08edbf73b2c6f117) 31 :=
  ScoreSeed.by_scores ([c5ebc4ff857464b5c, c472541cc211d714b, cc4bf4e8236fb0318] : List (Rule (edge c08edbf73b2c6f117))).get 31 14 19 (by decide) cdc11ce1917101de2

theorem s119r0t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 0 1) 31 :=
  SingleCatalog.placed _ c08edbf73b2c6f117 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c556078681e081a40) (by decide)

def c7145d0b47e542907 : Rule (edge ce40c4f22446155c2) :=
  labelled_rule ce40c4f22446155c2 c506505ea77394bb5 c0d8d3894c75d29ce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cc4209db4f7ee1a03) (by decide) (by decide)

theorem c5bcdce0a3ec36888 : Universal (edge ce40c4f22446155c2) 20 :=
  by_window ([ceffbef81a22ad66f, c1d3ac77b973ec1ed, c7145d0b47e542907] : List (Rule (edge ce40c4f22446155c2))).get 20 0 10 (by decide) (by decide)

def c5be84c53baedb4d2 : Rule (edge c98040c22c62515c4) :=
  labelled_rule c98040c22c62515c4 c506505ea77394bb5 ce40c4f22446155c2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c5bcdce0a3ec36888) (by decide) (by decide)

theorem c6b32481d66451b6a : Universal (edge c98040c22c62515c4) 24 :=
  by_window ([cc24176604a0ec222, c5be84c53baedb4d2] : List (Rule (edge c98040c22c62515c4))).get 24 0 12 (by decide) (by decide)

theorem cbb76b704efd15698 : Universal (edge c3491b33759690b67) 24 :=
  combine_pieces c3491b33759690b67 c98040c22c62515c4 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @c6b32481d66451b6a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc08f58fb8c24c41e : Rule (edge cfe085e63ef0845d1) :=
  labelled_rule cfe085e63ef0845d1 c506505ea77394bb5 c3491b33759690b67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cbb76b704efd15698) (by decide) (by decide)

theorem c5da99292e635a6fc : Universal (edge c4e0f02f948aa2db6) 20 :=
  combine_pieces c4e0f02f948aa2db6 c4ada01250e64a010 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @cf5e1cd769f34b877) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ccf6cbba8bea1a7b9 : Rule (edge cfe085e63ef0845d1) :=
  labelled_rule cfe085e63ef0845d1 c4038fb9b25c265fd c4e0f02f948aa2db6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c5da99292e635a6fc) (by decide) (by decide)

theorem cf76c6e55f2a83ad3 : Universal (edge cfe085e63ef0845d1) 33 :=
  ScoreSeed.by_scores ([c8ed3aefce17689a3, cc08f58fb8c24c41e, ccf6cbba8bea1a7b9] : List (Rule (edge cfe085e63ef0845d1))).get 33 15 19 (by decide) cd9f00f561f1d8102

theorem s119r1t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 1 1) 33 :=
  SingleCatalog.placed _ cfe085e63ef0845d1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf76c6e55f2a83ad3) (by decide)

theorem c0f4258649ca08237 : Universal (edge c177981e5e9325c01) 20 :=
  combine_pieces c177981e5e9325c01 c7c46064d974799f3 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 1 (by exact @cc2432c5b332a6e53) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cabd0509f7a787a31 : Rule (edge c40165edaf0d0cdf8) :=
  labelled_rule c40165edaf0d0cdf8 c506505ea77394bb5 c177981e5e9325c01 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c0f4258649ca08237) (by decide) (by decide)

theorem c1ace42ee25d1b9aa : Universal (edge c40165edaf0d0cdf8) 22 :=
  by_window ([cc42ad6ad73556978, cabd0509f7a787a31, c776590ea1dce903e, c183535a100941ded] : List (Rule (edge c40165edaf0d0cdf8))).get 22 0 10 (by decide) (by decide)

def ceba360b577de3a24 : Rule (edge c9cfa8349648415cb) :=
  labelled_rule c9cfa8349648415cb c506505ea77394bb5 c40165edaf0d0cdf8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1ace42ee25d1b9aa) (by decide) (by decide)

def ce6f707d2b2d5ac57 : Rule (edge c9cfa8349648415cb) :=
  labelled_rule c9cfa8349648415cb c1fbf6d32ad0cb882 c7c46064d974799f3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 20 (by exact @cb9ea8b28f7e03af2) (by exact @cc2432c5b332a6e53) (by decide) (by decide)

theorem ce3245b043c26d561 : Universal (edge c9cfa8349648415cb) 24 :=
  by_window ([cbf93a483d63d8906, ceba360b577de3a24, ce6f707d2b2d5ac57, c1cce7fa710dd29d4] : List (Rule (edge c9cfa8349648415cb))).get 24 0 12 (by decide) (by decide)

theorem c44ae4f78e2fa6a2c : Universal (edge c0477f0a9736d9cb9) 24 :=
  combine_pieces c0477f0a9736d9cb9 c9cfa8349648415cb c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @ce3245b043c26d561) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5951888d826b75f7 : Rule (edge c42c237478548f5f9) :=
  labelled_rule c42c237478548f5f9 c506505ea77394bb5 c0477f0a9736d9cb9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c44ae4f78e2fa6a2c) (by decide) (by decide)

def c2958e5b75a3c2eb5 : Rule (edge c42c237478548f5f9) :=
  labelled_rule c42c237478548f5f9 c23c160a343dda29e c4e0f02f948aa2db6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c5da99292e635a6fc) (by decide) (by decide)

theorem ca995f934c295ac80 : Universal (edge c42c237478548f5f9) 35 :=
  ScoreSeed.by_scores ([c92870f2a9758f27a, c5951888d826b75f7, c2958e5b75a3c2eb5] : List (Rule (edge c42c237478548f5f9))).get 35 16 19 (by decide) c6ab964285426767c

theorem s119r2t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c42c237478548f5f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca995f934c295ac80) (by decide)

theorem cde45314e4e4d61f7 : Universal (edge c62576fef9a4ce6ca) 16 :=
  combine_pieces c62576fef9a4ce6ca c4428b0f6eb45d3e1 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @c5ce721606338da1f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cefbff2fa9d479ce5 : Rule (edge cc2fc9418d9a0c3ec) :=
  labelled_rule cc2fc9418d9a0c3ec c506505ea77394bb5 c62576fef9a4ce6ca ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cde45314e4e4d61f7) (by decide) (by decide)

theorem c3664d91fe19e0cb1 : Universal (edge cc2fc9418d9a0c3ec) 18 :=
  by_window ([c43e2a3aa2d96cd17, cefbff2fa9d479ce5, c6f0fbe721a469100] : List (Rule (edge cc2fc9418d9a0c3ec))).get 18 0 9 (by decide) (by decide)

def c6c2eafffdc9a387e : Rule (edge c5a49dee0bd850750) :=
  labelled_rule c5a49dee0bd850750 c506505ea77394bb5 cc2fc9418d9a0c3ec ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c3664d91fe19e0cb1) (by decide) (by decide)

def cb963d383d153fd81 : Rule (edge c5a49dee0bd850750) :=
  labelled_rule c5a49dee0bd850750 c1fbf6d32ad0cb882 c4428b0f6eb45d3e1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 16 (by exact @cb9ea8b28f7e03af2) (by exact @c5ce721606338da1f) (by decide) (by decide)

theorem cc2b0091c89bfd426 : Universal (edge c5a49dee0bd850750) 20 :=
  by_window ([c0534f0bdcfa07442, c6c2eafffdc9a387e, cb963d383d153fd81] : List (Rule (edge c5a49dee0bd850750))).get 20 0 10 (by decide) (by decide)

def c908b39d2f36475e0 : Rule (edge c31eb67eb996a70ae) :=
  labelled_rule c31eb67eb996a70ae c506505ea77394bb5 c5a49dee0bd850750 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cc2b0091c89bfd426) (by decide) (by decide)

def cf3552d662dd5b55f : Rule (edge cc85ec39431230950) :=
  labelled_rule cc85ec39431230950 c506505ea77394bb5 c3c28d6a26825ec41 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c707a6446591cb88b) (by decide) (by decide)

theorem c10766f5903814ce4 : Universal (edge cc85ec39431230950) 14 :=
  ScoreSeed.by_scores ([c5a34b32cf61a1828, c115ff58ecc976d32, cf3552d662dd5b55f] : List (Rule (edge cc85ec39431230950))).get 14 5 7 (by decide) (PortOrder.turn_middle (D:=edge cc85ec39431230950) (E:=edge c5f2f8f9bcdc617e0) (by decide) ce354c6a558196c08 (by decide))

def c91f2952b695c0a2f : Rule (edge c35deec2a769a83ff) :=
  labelled_rule c35deec2a769a83ff c506505ea77394bb5 cc85ec39431230950 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c10766f5903814ce4) (by decide) (by decide)

theorem cef72ed3971847b03 : Universal (edge c35deec2a769a83ff) 16 :=
  by_window ([cd34451a9680aebe2, c91f2952b695c0a2f] : List (Rule (edge c35deec2a769a83ff))).get 16 0 8 (by decide) (by decide)

def ca98023124d2054c1 : Rule (edge ce2d3d02f9aef6bf5) :=
  labelled_rule ce2d3d02f9aef6bf5 c506505ea77394bb5 c35deec2a769a83ff ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cef72ed3971847b03) (by decide) (by decide)

theorem ca419277c44b26ebf : Universal (edge ce2d3d02f9aef6bf5) 19 :=
  by_window ([c87125602078c43d1, ca98023124d2054c1] : List (Rule (edge ce2d3d02f9aef6bf5))).get 19 0 8 (by decide) (by decide)

def cc30cb139993e2c56 : Rule (edge c31eb67eb996a70ae) :=
  labelled_rule c31eb67eb996a70ae c1fbf6d32ad0cb882 ce2d3d02f9aef6bf5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cb9ea8b28f7e03af2) (by exact @ca419277c44b26ebf) (by decide) (by decide)

theorem c899fe27826eb492e : Universal (edge c31eb67eb996a70ae) 22 :=
  ScoreSeed.by_scores ([cc7251e6d645271f7, c36eba5c7220f0fcd, c908b39d2f36475e0, cc30cb139993e2c56] : List (Rule (edge c31eb67eb996a70ae))).get 22 8 11 (by decide) (PortOrder.turn_middle (D:=edge c31eb67eb996a70ae) (E:=edge cfcb9f7b3f7be78cc) (by decide) c52be01b0d1e8f844 (by decide))

theorem ca85d21c81d3e3d58 : Universal (edge c44067902c04c9d40) 22 :=
  combine_pieces c44067902c04c9d40 c31eb67eb996a70ae c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 2 (by exact @c899fe27826eb492e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ccf25de2f11a79594 : Rule (edge c520d6df30723fc3e) :=
  labelled_rule c520d6df30723fc3e c506505ea77394bb5 c44067902c04c9d40 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca85d21c81d3e3d58) (by decide) (by decide)

theorem cee72ddbb7b64eae9 : Universal (edge c520d6df30723fc3e) 33 :=
  PortOrder.by_crossing ([ccf25de2f11a79594] : List (Rule (edge c520d6df30723fc3e))).get ([c08028e680191116f, cf9550932a3f8b0c7] : List (PortOrder.Rule (edge c520d6df30723fc3e))).get 33 16 (by decide) (by decide) (by decide)

theorem s119r0t2 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true 0 2) 33 :=
  SingleCatalog.placed _ c520d6df30723fc3e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cee72ddbb7b64eae9) (by decide)

theorem s119proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true r t)
    (29+2*r+2*t+s119cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6c6fa84e83e4328a) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s119cost r t)
  unfold s119cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s119r0t2 R ht
  exact s119tail r t _ (by omega) (by omega) R ht

noncomputable def s119 : SingleCatalog.Site :=
  ⟨"c16-328613592",c6c6fa84e83e4328a,8,true,s119cost,1,s119cap,fun r t => by exact @s119proved r t⟩

theorem s120pruned (j e : ℕ) (small : 12+j<20) (enough : s120coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4ada01250e64a010) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc7bc9207f47ab7df (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7fba49860e561cda) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb4376c14f28d4ac9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1122ac9f22a43744) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c61ae6629c09b00d6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cb54ed2fcc12444d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c382e9dad7222949c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c070fb43795fdc373) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca44bb3fcce5e5ba2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c94d401075259f23c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8ef3a1cf5abedb0d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c404593d64ecd9907) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1b3b8d20b8ded873 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c5a0002a01d211de9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca1d4869f5545b1b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb0693a855290d2e8) (by omega)

theorem s120tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s120coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6c6fa84e83e4328a)) (p:=12) (edge c4ada01250e64a010) {0} 3 ⟨s120labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c4ada01250e64a010) {0} (by exact @cf5e1cd769f34b877)
    (by omega) (by decide) (fun h => by exact @s120pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s120r0t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c6c6fa84e83e4328a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4ca6fc59001fb954) (by decide)

theorem cc202eba182e27f25 : Universal (edge c79b0f7556854b7ae) 31 :=
  LeafCertificates.relabel c79b0f7556854b7ae cd8f6dd0342e57260 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16]).get false (by decide) (by decide) (by exact @cd7dfd89ea58251ab) (by decide)

theorem s120r1t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c79b0f7556854b7ae (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc202eba182e27f25) (by decide)

theorem c2e85d4748d4eb0ef : Universal (edge c85ca54f64a7ea2bf) 33 :=
  LeafCertificates.relabel c85ca54f64a7ea2bf cadb4365fd9133e32 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17]).get false (by decide) (by decide) (by exact @c95e5ddab6f381b1b) (by decide)

theorem s120r2t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c85ca54f64a7ea2bf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c2e85d4748d4eb0ef) (by decide)

theorem c9017c790d90d8545 : Universal (edge c557be5b7d8d02be6) 35 :=
  LeafCertificates.relabel c557be5b7d8d02be6 cfaf14cdfc904dffc ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17, 18]).get false (by decide) (by decide) (by exact @cd6d5e7a838a6c436) (by decide)

theorem s120r3t0 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c557be5b7d8d02be6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c9017c790d90d8545) (by decide)

theorem c2a8682d6e315833d : Universal (edge ce4eedf5123ee0b42) 31 :=
  LeafCertificates.relabel ce4eedf5123ee0b42 c08edbf73b2c6f117 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16]).get false (by decide) (by decide) (by exact @c556078681e081a40) (by decide)

theorem s120r0t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 0 1) 31 :=
  SingleCatalog.placed _ ce4eedf5123ee0b42 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c2a8682d6e315833d) (by decide)

theorem cfa5856e43ab03664 : Universal (edge c00eacd121d27fc36) 33 :=
  LeafCertificates.relabel c00eacd121d27fc36 cfe085e63ef0845d1 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17]).get false (by decide) (by decide) (by exact @cf76c6e55f2a83ad3) (by decide)

theorem s120r1t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c00eacd121d27fc36 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cfa5856e43ab03664) (by decide)

theorem c13a19ab9961dc912 : Universal (edge c79b392fb79ed52dd) 35 :=
  LeafCertificates.relabel c79b392fb79ed52dd c42c237478548f5f9 ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17, 18]).get false (by decide) (by decide) (by exact @ca995f934c295ac80) (by decide)

theorem s120r2t1 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c79b392fb79ed52dd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c13a19ab9961dc912) (by decide)

theorem c5f702341205615cc : Universal (edge cf14006ebed59f9ec) 33 :=
  LeafCertificates.relabel cf14006ebed59f9ec c520d6df30723fc3e ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 16, 17]).get false (by decide) (by decide) (by exact @cee72ddbb7b64eae9) (by decide)

theorem s120r0t2 : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true 0 2) 33 :=
  SingleCatalog.placed _ cf14006ebed59f9ec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5f702341205615cc) (by decide)

theorem s120proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true r t)
    (29+2*r+2*t+s120cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6c6fa84e83e4328a) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s120cost r t)
  unfold s120cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s120r0t2 R ht
  exact s120tail r t _ (by omega) (by omega) R ht

noncomputable def s120 : SingleCatalog.Site :=
  ⟨"c16-328613592",c6c6fa84e83e4328a,12,true,s120cost,1,s120cap,fun r t => by exact @s120proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

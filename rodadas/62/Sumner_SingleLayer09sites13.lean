import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x02
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x08
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x04
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s17tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s17coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c733d430da75a704e)) (p:=10) (edge cadcae52664f8a659) {1} 3 ⟨s17labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cadcae52664f8a659) {1} (by exact @c7a3775300fa9f25a)
    (by omega) (by decide) (fun h => by exact @s17pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s17proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c733d430da75a704e) 10 true r t)
    (29+2*r+2*t+s17cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c733d430da75a704e) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s17cost r t)
  unfold s17cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s17r0t2 R ht
  exact s17tail r t _ (by omega) (by omega) R ht

noncomputable def s17 : SingleCatalog.Site :=
  ⟨"c16-028560468",c733d430da75a704e,10,true,s17cost,0,s17cap,fun r t => by exact @s17proved r t⟩

theorem c91c9e831bd2b0592 : Universal (edge c7cf82ecde0975313) 36 :=
  ScoreSeed.by_scores ([cb6fc2edcefac4894, c31a07de2704933f9] : List (Rule (edge c7cf82ecde0975313))).get 36 14 19 (by decide) cf7e7bd0764a35084

theorem s30r3t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 3 0) 36 :=
  SingleCatalog.placed _ c7cf82ecde0975313 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c91c9e831bd2b0592) (by decide)

theorem s30r4t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 4 0) 37 :=
  SingleCatalog.placed _ cffb7e3cb6ad4bf2c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce4a0dc2e2db3f8d4) (by decide)

theorem s30r5t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 5 0) 39 :=
  SingleCatalog.placed _ ce79217ca34e5e2b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c83ef4c07ffcc2df8) (by decide)

def c89d282007db4d828 : Rule (edge cc7a67001303af2b4) :=
  labelled_rule cc7a67001303af2b4 c68ad91129bde52b6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    26 0 (by exact @cdb610428a4de3835) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc55067f396242c5f : Universal (edge cc7a67001303af2b4) 41 :=
  ScoreSeed.by_scores ([c6adcef218f29cc8c, c89d282007db4d828, c4b781f41ee0e6b80] : List (Rule (edge cc7a67001303af2b4))).get 41 19 22 (by decide) c57317c0673083f8a

theorem s30r6t0 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 6 0) 41 :=
  SingleCatalog.placed _ cc7a67001303af2b4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cc55067f396242c5f) (by decide)

theorem ca333c623afb3443d : Universal (edge c26734c9b45609a46) 18 :=
  combine_pieces c26734c9b45609a46 c14e8e26fea08bca6 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 6 (by exact @c2ed22fe566712117) (by exact @c7997240998929960) (by decide) (by decide)

def cb256bceaf78db727 : Rule (edge cf32c52efb5c20e25) :=
  labelled_rule cf32c52efb5c20e25 c506505ea77394bb5 c26734c9b45609a46 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @ca333c623afb3443d) (by decide) (by decide)

theorem cea49c24be1bb09f2 : Universal (edge cf32c52efb5c20e25) 33 :=
  ScoreSeed.by_scores ([cb256bceaf78db727, c6cb7f1f912907c0f] : List (Rule (edge cf32c52efb5c20e25))).get 33 12 17 (by decide) cbc39f6aa3ac995db

theorem s30r1t1 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 1 1) 33 :=
  SingleCatalog.placed _ cf32c52efb5c20e25 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cea49c24be1bb09f2) (by decide)

theorem s30r2t1 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 2 1) 36 :=
  SingleCatalog.placed _ cf7b4b187cddf0585 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cf2359448ecbc3643) (by decide)

def c554c228f1a278c83 : Rule (edge cf77ca607f9d2a3b9) :=
  labelled_rule cf77ca607f9d2a3b9 cadb8f3d30c9ae04b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @c6164692bfd9823b3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0d5a83219180aacb : Universal (edge cf77ca607f9d2a3b9) 37 :=
  ScoreSeed.by_scores ([c5c681cdd1542337e, c554c228f1a278c83, cf6d577d4ebad7242] : List (Rule (edge cf77ca607f9d2a3b9))).get 37 15 20 (by decide) c1d0b1777e97a18b7

theorem s30r3t1 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 3 1) 37 :=
  SingleCatalog.placed _ cf77ca607f9d2a3b9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c0d5a83219180aacb) (by decide)

theorem c6e8f9eee286e708e : Universal (edge cc1af3586962d0c68) 24 :=
  combine_pieces cc1af3586962d0c68 c131a271f6d404c95 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 10 (by exact @c1149b38888944d31) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c1adae5d59e1adf16 : Rule (edge c42047de86a802b57) :=
  labelled_rule c42047de86a802b57 cc1af3586962d0c68 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    24 0 (by exact @c6e8f9eee286e708e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8fe9f769d63803c1 : Universal (edge c42047de86a802b57) 39 :=
  ScoreSeed.by_scores ([c35b0846022721c9c, c1adae5d59e1adf16, ca34c474042e4b764] : List (Rule (edge c42047de86a802b57))).get 39 17 21 (by decide) c8034e1c7f3015817

theorem s30r4t1 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 4 1) 39 :=
  SingleCatalog.placed _ c42047de86a802b57 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8fe9f769d63803c1) (by decide)

theorem s30r0t2 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 0 2) 33 :=
  SingleCatalog.placed _ cbc821605987204f0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cf30e8d9b51cc95da) (by decide)

theorem s30r1t2 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 1 2) 35 :=
  SingleCatalog.placed _ c983fa9c0dff7eefe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c25e6e9333b2b4a33) (by decide)

def cadcc687c4eb76437 : Rule (edge c7ccd9bfd75cee5a8) :=
  labelled_rule c7ccd9bfd75cee5a8 cdae85dd84a258dfa c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @ceb9324859bcbeeea) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccccdf53b657d51b0 : Universal (edge c7ccd9bfd75cee5a8) 37 :=
  ScoreSeed.by_scores ([c5255880ab52a9256, cadcc687c4eb76437, c274db9dee5f816a0] : List (Rule (edge c7ccd9bfd75cee5a8))).get 37 15 20 (by decide) ca37bf0a98bba4114

theorem s30r2t2 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 2 2) 37 :=
  SingleCatalog.placed _ c7ccd9bfd75cee5a8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @ccccdf53b657d51b0) (by decide)

theorem ca78ed3ba059318ba : Universal (edge c324e2670c01ddf5c) 35 :=
  PortOrder.by_crossing ([ce1e88b56553d9e27] : List (Rule (edge c324e2670c01ddf5c))).get ([c74af1c0edf3a38ff, ca8664271adfa2337] : List (PortOrder.Rule (edge c324e2670c01ddf5c))).get 35 17 (by decide) (by decide) (by decide)

theorem s30r0t3 : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false 0 3) 35 :=
  SingleCatalog.placed _ c324e2670c01ddf5c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @ca78ed3ba059318ba) (by decide)

theorem s30proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false r t)
    (29+2*r+2*t+s30cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9a2f05b087a0f332) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s30cost r t)
  unfold s30cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s30r0t3 R ht
  exact s30tail r t _ (by omega) (by omega) R ht

noncomputable def s30 : SingleCatalog.Site :=
  ⟨"c16-028623845",c9a2f05b087a0f332,2,false,s30cost,1,s30cap,fun r t => by exact @s30proved r t⟩

theorem s31r1t0 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 1 0) 31 :=
  SingleCatalog.placed _ ce958035e5d86f5ac (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c7498d3b1db0942f1) (by decide)

theorem c26ea1be4a49016ae : Universal (edge c99818d1ff75ac85b) 23 :=
  ScoreSeed.by_scores ([cf7430a55919a4e3f, c162c8545c670af2c, c16968f7906c6b694] : List (Rule (edge c99818d1ff75ac85b))).get 23 8 11 (by decide) cf3d4d809aabcfff0

theorem ce670e274acc695e4 : Universal (edge ca460832a193a1da2) 23 :=
  combine_pieces ca460832a193a1da2 c99818d1ff75ac85b c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 3 (by exact @c26ea1be4a49016ae) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3cab0906d65e4de2 : Rule (edge c8d9ea30a502935e2) :=
  labelled_rule c8d9ea30a502935e2 c506505ea77394bb5 ca460832a193a1da2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @ce670e274acc695e4) (by decide) (by decide)

theorem cbee23edaafa5ded2 : Universal (edge c8d9ea30a502935e2) 33 :=
  ScoreSeed.by_scores ([c98152df28cb16b51, c7922d914f066ff3c, c3cab0906d65e4de2] : List (Rule (edge c8d9ea30a502935e2))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c8d9ea30a502935e2) (E:=edge c1fb8e50a4d5dc82b) (by decide) c6d02eb578fcaff92 (by decide))

theorem s31r2t0 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c8d9ea30a502935e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cbee23edaafa5ded2) (by decide)

def cb09b66e2bfb5a325 : Rule (edge ce70e1cc42e586717) :=
  labelled_rule ce70e1cc42e586717 c4781a4657d72e7b6 cd685f5dfb4106c8c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    1 20 (by exact @cd06fbaed28e3fe49) (by exact @cae312359b58f5bea) (by decide) (by decide)

theorem cff4219c2cd99822f : Universal (edge c4373a768531565ed) 23 :=
  LeafCertificates.relabel c4373a768531565ed c99818d1ff75ac85b ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5, 12, 13]).get false (by decide) (by decide) (by exact @c26ea1be4a49016ae) (by decide)

def c99a322a3c2a20d06 : Rule (edge c702b98f5daaf9a02) :=
  labelled_rule c702b98f5daaf9a02 c506505ea77394bb5 c4373a768531565ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cff4219c2cd99822f) (by decide) (by decide)

theorem c7f148de6401c7610 : Universal (edge c702b98f5daaf9a02) 24 :=
  by_window ([c66ae471705e819b8, c732f201fdb0125fe, c99a322a3c2a20d06] : List (Rule (edge c702b98f5daaf9a02))).get 24 0 12 (by decide) (by decide)

theorem c3b4e3481433ac5ca : Universal (edge cfff513f71c43ddc8) 24 :=
  combine_pieces cfff513f71c43ddc8 c702b98f5daaf9a02 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 3 (by exact @c7f148de6401c7610) (by exact @c23283b870e88006f) (by decide) (by decide)

def cead0173463991289 : Rule (edge ce70e1cc42e586717) :=
  labelled_rule ce70e1cc42e586717 c506505ea77394bb5 cfff513f71c43ddc8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c3b4e3481433ac5ca) (by decide) (by decide)

theorem cc93560c2ccb4656c : Universal (edge ce70e1cc42e586717) 35 :=
  ScoreSeed.by_scores ([c3a928b7a03c2a02a, cb09b66e2bfb5a325, cead0173463991289] : List (Rule (edge ce70e1cc42e586717))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge ce70e1cc42e586717) (E:=edge c49270ba79b3d01c5) (by decide) ca0c3762cd11971ae (by decide))

theorem s31r3t0 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 3 0) 35 :=
  SingleCatalog.placed _ ce70e1cc42e586717 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cc93560c2ccb4656c) (by decide)

theorem cb28f6633c3b2f587 : Universal (edge c18b50b1cf3e8d147) 24 :=
  combine_pieces c18b50b1cf3e8d147 c149549a256df120b c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 3 (by exact @cfd1e24c23a41ba63) (by exact @c23283b870e88006f) (by decide) (by decide)

def cbe7992347e09be89 : Rule (edge ce0e10d5e90924ace) :=
  labelled_rule ce0e10d5e90924ace c506505ea77394bb5 c18b50b1cf3e8d147 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cb28f6633c3b2f587) (by decide) (by decide)

theorem c4f7fdde2f56f07d2 : Universal (edge ce0e10d5e90924ace) 37 :=
  ScoreSeed.by_scores ([ceaf900914f1e9509, c5858e78d58b50a6e, cbe7992347e09be89, cd414f4c29826ec24] : List (Rule (edge ce0e10d5e90924ace))).get 37 16 20 (by decide) (PortOrder.turn_middle (D:=edge ce0e10d5e90924ace) (E:=edge c895456ec4661b764) (by decide) cc04b6c649439bd79 (by decide))

theorem s31r4t0 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 4 0) 37 :=
  SingleCatalog.placed _ ce0e10d5e90924ace (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4f7fdde2f56f07d2) (by decide)

theorem cb2ab50b338fcd9e9 : Universal (edge ce98913581fad03a7) 22 :=
  combine_pieces ce98913581fad03a7 c614cfc68f3872366 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @c07b169eb5211608a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c82fdcbec60db8ad5 : Rule (edge cc2d0c5c074e9a1fa) :=
  labelled_rule cc2d0c5c074e9a1fa c506505ea77394bb5 ce98913581fad03a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cb2ab50b338fcd9e9) (by decide) (by decide)

theorem c8dab02608a757513 : Universal (edge cc2d0c5c074e9a1fa) 33 :=
  ScoreSeed.by_scores ([c35ea6722991d602f, c2d24ebddef565b9f, c82fdcbec60db8ad5] : List (Rule (edge cc2d0c5c074e9a1fa))).get 33 14 18 (by decide) c435586a876397ba4

theorem s31r1t1 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 1 1) 33 :=
  SingleCatalog.placed _ cc2d0c5c074e9a1fa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c8dab02608a757513) (by decide)

theorem cddc93b8749ad59ed : Universal (edge c90386858da001593) 23 :=
  ScoreSeed.by_scores ([c7195215e1d9ac0bc, c796458e4595482b9, c540e648c22be9a13] : List (Rule (edge c90386858da001593))).get 23 7 11 (by decide) c51a617f274ce3825

theorem ca4f7c5b91b0432bb : Universal (edge c54ac2c7d1bf21efe) 23 :=
  combine_pieces c54ac2c7d1bf21efe c90386858da001593 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 3 (by exact @cddc93b8749ad59ed) (by exact @c23283b870e88006f) (by decide) (by decide)

def cc33da1e73e916131 : Rule (edge cbbe9cbc310047960) :=
  labelled_rule cbbe9cbc310047960 c506505ea77394bb5 c54ac2c7d1bf21efe ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @ca4f7c5b91b0432bb) (by decide) (by decide)

theorem c7b981ad315fc359f : Universal (edge cbbe9cbc310047960) 35 :=
  ScoreSeed.by_scores ([c589fab6625081bc6, cdd9239078ba582ca, cc33da1e73e916131] : List (Rule (edge cbbe9cbc310047960))).get 35 15 19 (by decide) c09865bb2656ca46d

theorem s31r2t1 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 2 1) 35 :=
  SingleCatalog.placed _ cbbe9cbc310047960 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c7b981ad315fc359f) (by decide)

theorem c8833b8700816767e : Universal (edge cf0cf6fb19032711f) 21 :=
  combine_pieces cf0cf6fb19032711f cd0f78e45e6857cd5 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 8 (by exact @c0aef70e4f041f93c) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def cc287eb231a704d51 : Rule (edge cefa9fcded9484e30) :=
  labelled_rule cefa9fcded9484e30 c4781a4657d72e7b6 cf0cf6fb19032711f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    1 21 (by exact @cd06fbaed28e3fe49) (by exact @c8833b8700816767e) (by decide) (by decide)

theorem cb6ab1187dacb5f34 : Universal (edge cbb988d2cd31518b6) 23 :=
  LeafCertificates.relabel cbb988d2cd31518b6 c90386858da001593 ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 5, 13, 14]).get false (by decide) (by decide) (by exact @cddc93b8749ad59ed) (by decide)

def c2af6cc4cee278cdf : Rule (edge c5bf2cb847ba62f6b) :=
  labelled_rule c5bf2cb847ba62f6b c506505ea77394bb5 cbb988d2cd31518b6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cb6ab1187dacb5f34) (by decide) (by decide)

theorem c80e6988caaaac9d3 : Universal (edge c5bf2cb847ba62f6b) 24 :=
  by_window ([c9271dcdecb982244, c337509a9217cae70, c2af6cc4cee278cdf] : List (Rule (edge c5bf2cb847ba62f6b))).get 24 0 12 (by decide) (by decide)

theorem cd9d2c379dfb1e41f : Universal (edge cfcd591aecb0de086) 24 :=
  combine_pieces cfcd591aecb0de086 c5bf2cb847ba62f6b c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 3 (by exact @c80e6988caaaac9d3) (by exact @c23283b870e88006f) (by decide) (by decide)

def cdff1b9e66396b937 : Rule (edge cefa9fcded9484e30) :=
  labelled_rule cefa9fcded9484e30 c506505ea77394bb5 cfcd591aecb0de086 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cd9d2c379dfb1e41f) (by decide) (by decide)

theorem c7a8bf0aa33585f9a : Universal (edge cefa9fcded9484e30) 37 :=
  ScoreSeed.by_scores ([c8f6b572c8f63f8aa, cc287eb231a704d51, cdff1b9e66396b937] : List (Rule (edge cefa9fcded9484e30))).get 37 16 20 (by decide) c0153268b712b18ea

theorem s31r3t1 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 3 1) 37 :=
  SingleCatalog.placed _ cefa9fcded9484e30 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c7a8bf0aa33585f9a) (by decide)

theorem c0e56e5668f0c6737 : Universal (edge c2d5f937cb7a68968) 22 :=
  ScoreSeed.by_scores ([cdfdf96c9de8ddd9b, c17ad29102526a568, cc5d13a54e7d7cc87] : List (Rule (edge c2d5f937cb7a68968))).get 22 7 11 (by decide) c98bb135903453d24

theorem ca2c4a8291be5b34f : Universal (edge cb40d201c465957bf) 22 :=
  combine_pieces cb40d201c465957bf c2d5f937cb7a68968 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 3 (by exact @c0e56e5668f0c6737) (by exact @c23283b870e88006f) (by decide) (by decide)

def c76d02d839723314c : Rule (edge c7c74bd998d86c53a) :=
  labelled_rule c7c74bd998d86c53a c506505ea77394bb5 cb40d201c465957bf ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca2c4a8291be5b34f) (by decide) (by decide)

theorem c3357b5cd125aa574 : Universal (edge c7c74bd998d86c53a) 33 :=
  PortOrder.by_crossing ([c78db843845649e5f, c76d02d839723314c] : List (Rule (edge c7c74bd998d86c53a))).get ([cc52a1189cc76d59c, ca110e4171dd1a029] : List (PortOrder.Rule (edge c7c74bd998d86c53a))).get 33 16 (by decide) (by decide) (by decide)

theorem s31r0t2 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c7c74bd998d86c53a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c3357b5cd125aa574) (by decide)

theorem cb56e691f6d559e20 : Universal (edge ce638a1573bdc3dd0) 16 :=
  ScoreSeed.by_scores ([cfd865025669bcb5e, cf5cd1ee9549fb530, ce50de07f01f503cc] : List (Rule (edge ce638a1573bdc3dd0))).get 16 5 12 (by decide) (PortOrder.turn_middle (D:=edge ce638a1573bdc3dd0) (E:=edge c470f77310ea1e43d) (by decide) c993dc21b882dfb06 (by decide))

theorem cb36f8462bfacdf14 : Universal (edge cf40a52f73b53c4d7) 16 :=
  combine_pieces cf40a52f73b53c4d7 ce638a1573bdc3dd0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr 0, .inr 1, .inr 2, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 3 (by exact @cb56e691f6d559e20) (by exact @c23283b870e88006f) (by decide) (by decide)

def c4fbd70a665f33cbc : Rule (edge c49afa4eabbd4a0bf) :=
  labelled_rule c49afa4eabbd4a0bf c506505ea77394bb5 cf40a52f73b53c4d7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cb36f8462bfacdf14) (by decide) (by decide)

theorem c70ce27e9c77e66d0 : Universal (edge c49afa4eabbd4a0bf) 23 :=
  ScoreSeed.by_scores ([c5051e7140692016f, cb863accebb9fdf90, c4fbd70a665f33cbc] : List (Rule (edge c49afa4eabbd4a0bf))).get 23 7 11 (by decide) c074a3348a0976280

theorem c8b2f8efa60b73463 : Universal (edge c3e3e48608f8bb805) 23 :=
  combine_pieces c3e3e48608f8bb805 c49afa4eabbd4a0bf c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 3 (by exact @c70ce27e9c77e66d0) (by exact @c23283b870e88006f) (by decide) (by decide)

def ca0a6b301842bdc25 : Rule (edge c36c0380b3d4fd9d5) :=
  labelled_rule c36c0380b3d4fd9d5 c506505ea77394bb5 c3e3e48608f8bb805 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c8b2f8efa60b73463) (by decide) (by decide)

theorem c14069457bec8a42b : Universal (edge c36c0380b3d4fd9d5) 35 :=
  PortOrder.by_crossing ([c07f35271837c3465, ca0a6b301842bdc25] : List (Rule (edge c36c0380b3d4fd9d5))).get ([c7dfc9650ea9ed40f, ca4d258e4be2980b7] : List (PortOrder.Rule (edge c36c0380b3d4fd9d5))).get 35 17 (by decide) (by decide) (by decide)

theorem s31r1t2 : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true 1 2) 35 :=
  SingleCatalog.placed _ c36c0380b3d4fd9d5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c14069457bec8a42b) (by decide)

theorem s31proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true r t)
    (29+2*r+2*t+s31cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ced6d5771dba5c9ca) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s31cost r t)
  unfold s31cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s31r1t2 R ht
  exact s31tail r t _ (by omega) (by omega) R ht

noncomputable def s31 : SingleCatalog.Site :=
  ⟨"c16-028624606",ced6d5771dba5c9ca,6,true,s31cost,1,s31cap,fun r t => by exact @s31proved r t⟩

theorem s42pruned (j e : ℕ) (small : 12+j<20) (enough : s42coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0b59bc8fe857233a) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cce6c214f9be77f04 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6a7470237672a74f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb158cdb2caa8dd6b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c5247c0230b1ba959) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8dd11ba22e8fda82 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4f3f58fe9eb8cbe7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c529d5f621b76d76c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c9ed78eb4917c24cd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf684ff7998428323 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c0b893da607e59d3b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccdc90ee4077a9a8a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c89018accc06fb7a2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca7db14d14aac62fe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c1604035a8c22b3c8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c429c4a600b8b6b74 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cb1a59903f41416d9) (by omega)

theorem s42tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s42coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd2e8a4437a3ac5c9)) (p:=12) (edge c0b59bc8fe857233a) {11} 3 ⟨s42labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c0b59bc8fe857233a) {11} (by exact @c2eac77efd65f8560)
    (by omega) (by decide) (fun h => by exact @s42pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c24aa007338e615bc : Rule (edge ca06b6e6126e7fed3) :=
  labelled_rule ca06b6e6126e7fed3 c506505ea77394bb5 c0138dd6f6e593a7e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cda52b634fd492498) (by decide) (by decide)

theorem cecc2a0a363fd2a81 : Universal (edge ca06b6e6126e7fed3) 12 :=
  by_window ([c607bd3eb0a89e8d6, c24aa007338e615bc, c270e8cd6e784ff70, c566205d1d50e71f4] : List (Rule (edge ca06b6e6126e7fed3))).get 12 0 6 (by decide) (by decide)

def c13c4015ecd5fd996 : Rule (edge cdd068db4a9e52c49) :=
  labelled_rule cdd068db4a9e52c49 c506505ea77394bb5 ca06b6e6126e7fed3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cecc2a0a363fd2a81) (by decide) (by decide)

theorem c0652c5c02013eadf : Universal (edge cdd068db4a9e52c49) 14 :=
  by_window ([c6f9801297885d899, c13c4015ecd5fd996, ccf21a87dc9069ab4, ce85dccc333d42baf, c93c8cd59b64c12b2] : List (Rule (edge cdd068db4a9e52c49))).get 14 0 7 (by decide) (by decide)

theorem c7e93b93fd6db2de8 : Universal (edge cc01948607b972f41) 17 :=
  combine_pieces cc01948607b972f41 cdd068db4a9e52c49 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @c0652c5c02013eadf) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c959ed603a38cc399 : Rule (edge cd2e8a4437a3ac5c9) :=
  labelled_rule cd2e8a4437a3ac5c9 c506505ea77394bb5 cc01948607b972f41 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7e93b93fd6db2de8) (by decide) (by decide)

theorem ce529cd63bbcd9462 : Universal (edge cd2e8a4437a3ac5c9) 29 :=
  ScoreSeed.by_scores ([cef774c37edec18a6, c959ed603a38cc399, c70276432ba9a7206] : List (Rule (edge cd2e8a4437a3ac5c9))).get 29 13 15 (by decide) (PortOrder.turn_middle (D:=edge cd2e8a4437a3ac5c9) (E:=edge cad559ff14c713156) (by decide) c2258be19a09e0d86 (by decide))

theorem s42r0t0 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cd2e8a4437a3ac5c9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce529cd63bbcd9462) (by decide)

theorem cf757899863de7752 : Universal (edge c3ced39baa63b33c1) 31 :=
  ScoreSeed.by_scores ([cde3cf0ed86cc0db9, c5a34494cdd6029ba, c0f078914f225fa8b] : List (Rule (edge c3ced39baa63b33c1))).get 31 14 15 (by decide) cee90f67d1dbbebe9

theorem s42r1t0 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c3ced39baa63b33c1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cf757899863de7752) (by decide)

theorem s42r4t0 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cb462044715601cb5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0595ccc0ea101f42) (by decide)

theorem c27159afa134ebac1 : Universal (edge c220e8ad0bc780338) 12 :=
  by_window ([cdd5f8730dff83ae0, c9cd85beeb5ab06c9, ca18fab75ce579bee] : List (Rule (edge c220e8ad0bc780338))).get 12 0 5 (by decide) (by decide)

def ccf90436890cd698a : Rule (edge c5faee841ae8c69ce) :=
  labelled_rule c5faee841ae8c69ce c506505ea77394bb5 c220e8ad0bc780338 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c27159afa134ebac1) (by decide) (by decide)

theorem c396b868a0fd06116 : Universal (edge c5faee841ae8c69ce) 14 :=
  by_window ([ce9bb2b34fba676c4, ccf90436890cd698a, cdc0ab45000a8aa71] : List (Rule (edge c5faee841ae8c69ce))).get 14 0 7 (by decide) (by decide)

def cbefa0e59331a6aa7 : Rule (edge c6913c19c9a9957fa) :=
  labelled_rule c6913c19c9a9957fa c506505ea77394bb5 c5faee841ae8c69ce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c396b868a0fd06116) (by decide) (by decide)

theorem c2db9d6dbcc0af4bc : Universal (edge c6913c19c9a9957fa) 16 :=
  by_window ([ce05f521331a77fa3, cbefa0e59331a6aa7, c70cd5a5ded5efcbe, c71a15d5c4f1bb40d] : List (Rule (edge c6913c19c9a9957fa))).get 16 0 7 (by decide) (by decide)

theorem cb8c5a3e130050623 : Universal (edge c29b3b5e68389c9e9) 18 :=
  combine_pieces c29b3b5e68389c9e9 c6913c19c9a9957fa ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c2db9d6dbcc0af4bc) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def c749e28711be8922c : Rule (edge ca5c5827e62772986) :=
  labelled_rule ca5c5827e62772986 c506505ea77394bb5 c29b3b5e68389c9e9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cb8c5a3e130050623) (by decide) (by decide)

theorem cc0480038de189024 : Universal (edge ca5c5827e62772986) 31 :=
  ScoreSeed.by_scores ([c37044016cb5aeffc, c749e28711be8922c, cc8e80cfc3133336b] : List (Rule (edge ca5c5827e62772986))).get 31 14 15 (by decide) c6ec52145f52eca88

theorem s42r0t1 : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true 0 1) 31 :=
  SingleCatalog.placed _ ca5c5827e62772986 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc0480038de189024) (by decide)

theorem s42proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true r t)
    (29+2*r+2*t+s42cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd2e8a4437a3ac5c9) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s42cost r t)
  unfold s42cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s42r0t2 R ht
  exact s42tail r t _ (by omega) (by omega) R ht

noncomputable def s42 : SingleCatalog.Site :=
  ⟨"c16-124412042",cd2e8a4437a3ac5c9,12,true,s42cost,0,s42cap,fun r t => by exact @s42proved r t⟩

theorem cf52a2e29dec8d5be : Universal (edge ceb002137545c53f6) 10 :=
  by_window ([c6efe9f14f376f4f1, c2caad7846d11d9aa, c30294e2018f76306] : List (Rule (edge ceb002137545c53f6))).get 10 0 5 (by decide) (by decide)

theorem c6651b253859a8f79 : Universal (edge ce5a567b30b041311) 14 :=
  combine_pieces ce5a567b30b041311 caa9b670edd814cb1 ceb002137545c53f6 ([.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 3, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    6 10 (by exact @c834a1ebfbea65086) (by exact @cf52a2e29dec8d5be) (by decide) (by decide)

def c10b76b41ba61f459 : Rule (edge c16b3176303640b02) :=
  labelled_rule c16b3176303640b02 c506505ea77394bb5 ce5a567b30b041311 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c6651b253859a8f79) (by decide) (by decide)

theorem cc44061edea782ad5 : Universal (edge c16b3176303640b02) 26 :=
  PortOrder.by_crossing ([c10b76b41ba61f459] : List (Rule (edge c16b3176303640b02))).get ([cefce5d5b88c081f8] : List (PortOrder.Rule (edge c16b3176303640b02))).get 26 13 (by decide) (by decide) (by decide)

theorem c732d926ffae9e033 : Universal (edge ca26511a0b7557936) 20 :=
  combine_pieces ca26511a0b7557936 c7679d6d837ea0dcb c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @cb9a01bae61eaeb5e) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cb5c538c2a3855798 : Rule (edge ceedc148918a57de6) :=
  labelled_rule ceedc148918a57de6 c506505ea77394bb5 ca26511a0b7557936 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c732d926ffae9e033) (by decide) (by decide)

theorem c3eb6d1c40ae64052 : Universal (edge ceedc148918a57de6) 34 :=
  ScoreSeed.by_scores ([c14d212221b58cfd1, cb5c538c2a3855798, c42f665ad639e5dda] : List (Rule (edge ceedc148918a57de6))).get 34 16 18 (by decide) c47224243b0a3b4c4

theorem c7509488983d1fc70 : Universal (edge cad42f6aff7683df6) 20 :=
  combine_pieces cad42f6aff7683df6 c7679d6d837ea0dcb c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @cb9a01bae61eaeb5e) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cb76d8b6c99e76370 : Rule (edge c7ba4c2aefef4e280) :=
  labelled_rule c7ba4c2aefef4e280 c506505ea77394bb5 cad42f6aff7683df6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c7509488983d1fc70) (by decide) (by decide)

theorem cf6264d2d1ec4f915 : Universal (edge c7ba4c2aefef4e280) 36 :=
  ScoreSeed.by_scores ([cf7946f4d3bdccbec, cb76d8b6c99e76370, c3a443c57c9e7ae2d] : List (Rule (edge c7ba4c2aefef4e280))).get 36 17 18 (by decide) c74078a38219b19a4

theorem cd011479bfaea70e1 : Universal (edge c09a78f3d7d17f22a) 20 :=
  combine_pieces c09a78f3d7d17f22a c7679d6d837ea0dcb c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @cb9a01bae61eaeb5e) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

def ca2f2e94b376fe33d : Rule (edge c7b23c75bcb3c8585) :=
  labelled_rule c7b23c75bcb3c8585 c506505ea77394bb5 c09a78f3d7d17f22a ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd011479bfaea70e1) (by decide) (by decide)

theorem cefdce1cbb1b66bb5 : Universal (edge c7b23c75bcb3c8585) 38 :=
  by_window ([ca2f2e94b376fe33d, c4e17c390957afa71] : List (Rule (edge c7b23c75bcb3c8585))).get 38 0 19 (by decide) (by decide)

theorem s43pruned (j e : ℕ) (small : 12+j<20) (enough : s43coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c7679d6d837ea0dcb) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7d95745049fb432f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c485461d5a0110037) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c16b3176303640b02 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cc44061edea782ad5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c88d1e627b0761e2c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c4b61ff81122827ee) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3dd3162e36d50b82 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7156936a7ebe97bf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc3ee1309bf13cbd7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cdc39c44b9aa9528d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceedc148918a57de6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c3eb6d1c40ae64052) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7ba4c2aefef4e280 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf6264d2d1ec4f915) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7b23c75bcb3c8585 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cefdce1cbb1b66bb5) (by omega)

theorem s43tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s43coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c7af033b912791a92)) (p:=12) (edge c7679d6d837ea0dcb) {11} 3 ⟨s43labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c7679d6d837ea0dcb) {11} (by exact @cb9a01bae61eaeb5e)
    (by omega) (by decide) (fun h => by exact @s43pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c35e1e3548936d348 : Universal (edge c6fd4c1011bce69df) 17 :=
  combine_pieces c6fd4c1011bce69df cdd068db4a9e52c49 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 6 (by exact @c0652c5c02013eadf) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c23f5bf6d9179f9d2 : Rule (edge c7af033b912791a92) :=
  labelled_rule c7af033b912791a92 c506505ea77394bb5 c6fd4c1011bce69df ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c35e1e3548936d348) (by decide) (by decide)

theorem c41c12233a6a49659 : Universal (edge c7af033b912791a92) 29 :=
  ScoreSeed.by_scores ([c5fb687c3802a6954, c23f5bf6d9179f9d2] : List (Rule (edge c7af033b912791a92))).get 29 13 16 (by decide) (PortOrder.turn_middle (D:=edge c7af033b912791a92) (E:=edge c5bbd1174d2870caa) (by decide) c49e15d18c0b024e2 (by decide))

theorem s43r0t0 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c7af033b912791a92 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c41c12233a6a49659) (by decide)

theorem cd0e54c0b72ee5fb9 : Universal (edge c8bc28a59c10f05e8) 31 :=
  ScoreSeed.by_scores ([cb0dead3968aef382, c4851c15b3fc63a2f] : List (Rule (edge c8bc28a59c10f05e8))).get 31 14 17 (by decide) (PortOrder.turn_middle (D:=edge c8bc28a59c10f05e8) (E:=edge cf59e687cb77d32e0) (by decide) cf583bd5a5c138628 (by decide))

theorem s43r1t0 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c8bc28a59c10f05e8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cd0e54c0b72ee5fb9) (by decide)

def c89fc766d263543a7 : Rule (edge c817d812d7dc9c0d1) :=
  labelled_rule c817d812d7dc9c0d1 c506505ea77394bb5 c46875971478dfab4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c5761156ac8fd957c) (by decide) (by decide)

theorem c5ca7cfadd5c65ab3 : Universal (edge c817d812d7dc9c0d1) 19 :=
  by_window ([c482e9cb89ec3fb5a, c1a86b1e21cb86334, c89fc766d263543a7] : List (Rule (edge c817d812d7dc9c0d1))).get 19 0 9 (by decide) (by decide)

theorem ca520fdc3e92eb936 : Universal (edge cdfeaf6b83b9b71ca) 19 :=
  combine_pieces cdfeaf6b83b9b71ca c817d812d7dc9c0d1 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    19 6 (by exact @c5ca7cfadd5c65ab3) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cdd393cd477ef9bd4 : Rule (edge c264ef744595a70dc) :=
  labelled_rule c264ef744595a70dc c506505ea77394bb5 cdfeaf6b83b9b71ca ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ca520fdc3e92eb936) (by decide) (by decide)

theorem c655e7afedcfc22ae : Universal (edge c264ef744595a70dc) 33 :=
  ScoreSeed.by_scores ([c42a8807c5c53f792, cdd393cd477ef9bd4] : List (Rule (edge c264ef744595a70dc))).get 33 15 18 (by decide) (PortOrder.turn_middle (D:=edge c264ef744595a70dc) (E:=edge c696b3a645cf8d9bc) (by decide) c0a2d6465244f5eb2 (by decide))

theorem s43r2t0 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c264ef744595a70dc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c655e7afedcfc22ae) (by decide)

def cb3a6d34f5c211d5e : Rule (edge cda78a8d771f9d45b) :=
  labelled_rule cda78a8d771f9d45b c506505ea77394bb5 c11b0c63e04ce2453 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cb4954863a2f487a3) (by decide) (by decide)

theorem c6e415294419bd412 : Universal (edge cda78a8d771f9d45b) 35 :=
  ScoreSeed.by_scores ([c8cbe2a6be22758e6, cb3a6d34f5c211d5e, c8c2cb25495b8ba28] : List (Rule (edge cda78a8d771f9d45b))).get 35 16 18 (by decide) (PortOrder.turn_middle (D:=edge cda78a8d771f9d45b) (E:=edge cd2c9e08066379f40) (by decide) c4f50a3c281850f89 (by decide))

theorem s43r3t0 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cda78a8d771f9d45b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c6e415294419bd412) (by decide)

def cf14cfb12a377af50 : Rule (edge c808a6665fed3ac0d) :=
  labelled_rule c808a6665fed3ac0d c318e866e782d32cc c67c7c4c61cbd6976 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @ca16789824b0ada41) (by decide) (by decide)

theorem c02a9ec3bdc17288b : Universal (edge c808a6665fed3ac0d) 23 :=
  by_window ([c8dcb723e66aa0c0b, cf14cfb12a377af50, c71aa711e028202d5] : List (Rule (edge c808a6665fed3ac0d))).get 23 2 9 (by decide) (by decide)

theorem c681909636d71db87 : Universal (edge c119cb4249de569eb) 23 :=
  combine_pieces c119cb4249de569eb c808a6665fed3ac0d caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c02a9ec3bdc17288b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cfd15daffc6f259c0 : Rule (edge cc9bcb6019eb5174b) :=
  labelled_rule cc9bcb6019eb5174b c506505ea77394bb5 c119cb4249de569eb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c681909636d71db87) (by decide) (by decide)

theorem c5c8f622084ef1c7d : Universal (edge cc9bcb6019eb5174b) 37 :=
  ScoreSeed.by_scores ([cf9daf0d68c369360, cfd15daffc6f259c0, cb62fe02dc16647e8] : List (Rule (edge cc9bcb6019eb5174b))).get 37 17 18 (by decide) c75e6937c60bf2512

theorem s43r4t0 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cc9bcb6019eb5174b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5c8f622084ef1c7d) (by decide)

theorem c3397540f58e7ea9a : Universal (edge c11162b28e56dd7d7) 18 :=
  combine_pieces c11162b28e56dd7d7 c6913c19c9a9957fa caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    16 6 (by exact @c2db9d6dbcc0af4bc) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c798e70245bc4b525 : Rule (edge c0e6cf8882cb8e88e) :=
  labelled_rule c0e6cf8882cb8e88e c506505ea77394bb5 c11162b28e56dd7d7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c3397540f58e7ea9a) (by decide) (by decide)

theorem c440daca1c40f8d5a : Universal (edge c0e6cf8882cb8e88e) 31 :=
  ScoreSeed.by_scores ([cc0eb1ec4e20dc3f2, c798e70245bc4b525] : List (Rule (edge c0e6cf8882cb8e88e))).get 31 14 17 (by decide) c4d9b6ce968e8605d

theorem s43r0t1 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c0e6cf8882cb8e88e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c440daca1c40f8d5a) (by decide)

theorem c1ecde1970e1d54c5 : Universal (edge c6b9400dfe3b914ea) 18 :=
  by_window ([cb48ffa8eab8c66fe, c744efb0b54f7a782, ca860fc2f30c8cb54] : List (Rule (edge c6b9400dfe3b914ea))).get 18 0 9 (by decide) (by decide)

theorem ce130c63c3b4f34f8 : Universal (edge cf17cfed3a217a7ca) 19 :=
  combine_pieces cf17cfed3a217a7ca c6b9400dfe3b914ea caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @c1ecde1970e1d54c5) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cb6f02e8748961b19 : Rule (edge c2c0ce567d51175a5) :=
  labelled_rule c2c0ce567d51175a5 c506505ea77394bb5 cf17cfed3a217a7ca ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce130c63c3b4f34f8) (by decide) (by decide)

theorem c9812ec179a8667f4 : Universal (edge c2c0ce567d51175a5) 33 :=
  ScoreSeed.by_scores ([cbcfd4a6475dc437e, cb6f02e8748961b19] : List (Rule (edge c2c0ce567d51175a5))).get 33 15 18 (by decide) c87eedbaad09b48a6

theorem s43r1t1 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c2c0ce567d51175a5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c9812ec179a8667f4) (by decide)

theorem c38b8363b9c093a87 : Universal (edge cde154ec02cc184e9) 20 :=
  by_window ([ca87b02e6773ca17b, c39835fb43877fdbf, c687d18bd3cc6917c, c934385c4f0c8184d] : List (Rule (edge cde154ec02cc184e9))).get 20 0 9 (by decide) (by decide)

theorem c04d43609b14ce11d : Universal (edge c00df8aeab075abd2) 20 :=
  combine_pieces c00df8aeab075abd2 cde154ec02cc184e9 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c38b8363b9c093a87) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c2099ab71017c5109 : Rule (edge c75898b0bdc017ed6) :=
  labelled_rule c75898b0bdc017ed6 c506505ea77394bb5 c00df8aeab075abd2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c04d43609b14ce11d) (by decide) (by decide)

theorem c169d25b9400ca114 : Universal (edge c75898b0bdc017ed6) 35 :=
  ScoreSeed.by_scores ([caaeb0a7e55ca82ff, c2099ab71017c5109, cdec464aa859b584c] : List (Rule (edge c75898b0bdc017ed6))).get 35 16 18 (by decide) c51d5cd502a488161

theorem s43r2t1 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c75898b0bdc017ed6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c169d25b9400ca114) (by decide)

theorem ca31d5194784ce5ca : Universal (edge c149d5fdc1702e371) 14 :=
  by_window ([c6d568c1dccdac31f, cbe414a2c5710b274, c0aa23ca96655e978] : List (Rule (edge c149d5fdc1702e371))).get 14 0 7 (by decide) (by decide)

def c691e250d09b913d8 : Rule (edge cbbc1216a540f49fd) :=
  labelled_rule cbbc1216a540f49fd c506505ea77394bb5 c149d5fdc1702e371 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @ca31d5194784ce5ca) (by decide) (by decide)

theorem c4c420e216c6909cb : Universal (edge cbbc1216a540f49fd) 16 :=
  by_window ([cab986967139e9e31, c34712ced28ac6564, c691e250d09b913d8] : List (Rule (edge cbbc1216a540f49fd))).get 16 0 7 (by decide) (by decide)

def c14455e82623d10e9 : Rule (edge c3ad34836abac26db) :=
  labelled_rule c3ad34836abac26db c506505ea77394bb5 cbbc1216a540f49fd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c4c420e216c6909cb) (by decide) (by decide)

def ce9f2fbffd27fe492 : Rule (edge c3ad34836abac26db) :=
  labelled_rule c3ad34836abac26db c318e866e782d32cc c48dce467bc428bae ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    2 15 (by exact @cdc2b1b079392c4a9) (by exact @ca0c8c35e88c5f6b4) (by decide) (by decide)

theorem ce6b6b0db8e366c81 : Universal (edge c3ad34836abac26db) 18 :=
  by_window ([cca6e7fe1332fa092, c14455e82623d10e9, ce9f2fbffd27fe492] : List (Rule (edge c3ad34836abac26db))).get 18 0 9 (by decide) (by decide)

theorem c1c356321f12e217d : Universal (edge c331b98e002a540cb) 19 :=
  combine_pieces c331b98e002a540cb c3ad34836abac26db caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 6 (by exact @ce6b6b0db8e366c81) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c4ee5814cdb82da91 : Rule (edge c284ed4125a0410f0) :=
  labelled_rule c284ed4125a0410f0 c506505ea77394bb5 c331b98e002a540cb ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c1c356321f12e217d) (by decide) (by decide)

theorem cce44a9e1574e1cdd : Universal (edge c284ed4125a0410f0) 33 :=
  ScoreSeed.by_scores ([c2eb5fd7f84ff4d58, c4ee5814cdb82da91] : List (Rule (edge c284ed4125a0410f0))).get 33 15 18 (by decide) c0d62947111fd4adf

theorem s43r0t2 : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c284ed4125a0410f0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cce44a9e1574e1cdd) (by decide)

theorem s43proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c7af033b912791a92) 12 true r t)
    (29+2*r+2*t+s43cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c7af033b912791a92) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s43cost r t)
  unfold s43cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s43r0t2 R ht
  exact s43tail r t _ (by omega) (by omega) R ht

noncomputable def s43 : SingleCatalog.Site :=
  ⟨"c16-124412114",c7af033b912791a92,12,true,s43cost,0,s43cap,fun r t => by exact @s43proved r t⟩

theorem s112tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s112coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c41a1000158cb117f)) (p:=12) (edge c7d3793fbc659d49c) {0} 3 ⟨s112labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c7d3793fbc659d49c) {0} (by exact @c13b89d0832e50336)
    (by omega) (by decide) (fun h => by exact @s112pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s112r5t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 5 0) 39 :=
  SingleCatalog.placed _ cecc49bcb97c55969 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c136692d522710474) (by decide)

noncomputable def c1d9bc155c9aa32c9 : PortOrder.Rule (edge cbc367f938379b711) :=
  PortOrder.labelled cbc367f938379b711 (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb7d7f0f6944ba2eb c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb7d7f0f6944ba2eb c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c6cf097d62901b617) (by exact @c7227043c9b76d235))
    c493e2c340f116be8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cbc367f938379b711.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb7d7f0f6944ba2eb c506505ea77394bb5) p)) (c493e2c340f116be8 e.1) (c493e2c340f116be8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c5594138da343e49a : Universal (edge cbc367f938379b711) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbc367f938379b711))).get ([c1d9bc155c9aa32c9, c6f52d55de06ad127] : List (PortOrder.Rule (edge cbc367f938379b711))).get 41 20 (by decide) (by decide) (by decide)

theorem s112r6t0 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 6 0) 41 :=
  SingleCatalog.placed _ cbc367f938379b711 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c5594138da343e49a) (by decide)

theorem caa38e1112a603333 : Universal (edge c2762b6f41fb53e79) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2762b6f41fb53e79))).get ([c4074365dd6657488, ca154607956f08356] : List (PortOrder.Rule (edge c2762b6f41fb53e79))).get 39 19 (by decide) (by decide) (by decide)

theorem s112r4t1 : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c2762b6f41fb53e79 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @caa38e1112a603333) (by decide)

theorem s112proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c41a1000158cb117f) 12 true r t)
    (29+2*r+2*t+s112cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c41a1000158cb117f) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s112cost r t)
  unfold s112cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s112r0t3 R ht
  exact s112tail r t _ (by omega) (by omega) R ht

noncomputable def s112 : SingleCatalog.Site :=
  ⟨"c16-328613546",c41a1000158cb117f,12,true,s112cost,0,s112cap,fun r t => by exact @s112proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

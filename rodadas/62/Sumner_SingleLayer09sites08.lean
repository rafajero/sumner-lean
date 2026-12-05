import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x10
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x03
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x01
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s9r6t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 6 0) 41 :=
  SingleCatalog.placed _ ccc97d45b318aab76 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c0356342f4b6dd56b) (by decide)

theorem s9proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true r t)
    (29+2*r+2*t+s9cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s9cost r t)
  unfold s9cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s9r0t3 R ht
  exact s9tail r t _ (by omega) (by omega) R ht

noncomputable def s9 : SingleCatalog.Site :=
  ⟨"c16-028560317",ccf3d6688d8d1faec,10,true,s9cost,0,s9cap,fun r t => by exact @s9proved r t⟩

theorem s48tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s48coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c15908ae6848d2539)) (p:=12) (edge cc4ad592b83dc5504) {11} 3 ⟨s48labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge cc4ad592b83dc5504) {11} (by exact @cb6ab2b2e16db4b9f)
    (by omega) (by decide) (fun h => by exact @s48pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s48r0t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c15908ae6848d2539 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c30db3546f4d32185) (by decide)

theorem s48r1t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c2a275066a0bc31f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c828f05f5e5936af7) (by decide)

theorem s48r2t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c4793e191b54b1fbd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c3cb2470f26c888ef) (by decide)

theorem s48r3t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 3 0) 35 :=
  SingleCatalog.placed _ ccaf4843d8cecaca7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce7fc560876397dcf) (by decide)

def cf501a7d1c10c8658 : Rule (edge c1f572f441ebd59fa) :=
  labelled_rule c1f572f441ebd59fa c506505ea77394bb5 ca7ec749a52f42305 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c5808fa32adfea482) (by decide) (by decide)

theorem c2d75271aa1921f4a : Universal (edge c1f572f441ebd59fa) 37 :=
  ScoreSeed.by_scores ([c2206534d12485ece, cf501a7d1c10c8658, c8ef10e993195a48e] : List (Rule (edge c1f572f441ebd59fa))).get 37 16 18 (by decide) c6ba72d659c3c389d

theorem s48r4t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c1f572f441ebd59fa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2d75271aa1921f4a) (by decide)

theorem s48r5t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c1b32239e44fba68c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c4bebd1a9dc3dc7f1) (by decide)

theorem s48r6t0 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 6 0) 41 :=
  SingleCatalog.placed _ ca6cd073026af7ccb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cf87bad41bfe69705) (by decide)

theorem ced866f68403d401d : Universal (edge c1914b8d39b66de7f) 31 :=
  ScoreSeed.by_scores ([c76bffb3133bcedf5, cf5d0a189ed7d774e] : List (Rule (edge c1914b8d39b66de7f))).get 31 13 17 (by decide) ca2546658c348dac7

theorem s48r0t1 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c1914b8d39b66de7f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @ced866f68403d401d) (by decide)

theorem ce4ae0e464da129c2 : Universal (edge cff1bf9da3d511108) 33 :=
  ScoreSeed.by_scores ([c8584f5173fed746e, c04da2a7ce7c3428c, c1a7b11df4c27ebcd] : List (Rule (edge cff1bf9da3d511108))).get 33 14 18 (by decide) cbde26e502c29a9c0

theorem s48r1t1 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cff1bf9da3d511108 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce4ae0e464da129c2) (by decide)

theorem cb339adba2f727e03 : Universal (edge cd40e23f9516ffa10) 35 :=
  ScoreSeed.by_scores ([cf7beb8e5322db061, c0819731155c3f7d7, cb7542bf5de4b1e3c] : List (Rule (edge cd40e23f9516ffa10))).get 35 15 18 (by decide) ce330cdd5d382e3a6

theorem s48r2t1 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cd40e23f9516ffa10 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cb339adba2f727e03) (by decide)

theorem cdb500876031f77e0 : Universal (edge ce71fba9479f3f704) 22 :=
  combine_pieces ce71fba9479f3f704 c667368ed80aa54a2 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c54a634628160f1cd) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cad73f0ab10a9d110 : Rule (edge cbcba2a233b10ec71) :=
  labelled_rule cbcba2a233b10ec71 c506505ea77394bb5 ce71fba9479f3f704 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cdb500876031f77e0) (by decide) (by decide)

theorem c79d8d833e785f369 : Universal (edge cbcba2a233b10ec71) 37 :=
  ScoreSeed.by_scores ([cebbf396dc7775bd9, cad73f0ab10a9d110, cd10a654b2f624534] : List (Rule (edge cbcba2a233b10ec71))).get 37 16 18 (by decide) cf0a6ff45ab4b9bfe

theorem s48r3t1 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 3 1) 37 :=
  SingleCatalog.placed _ cbcba2a233b10ec71 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c79d8d833e785f369) (by decide)

theorem s48r4t1 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 4 1) 39 :=
  SingleCatalog.placed _ ce9bae1ca547660d6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ccdf6655d7e84f8df) (by decide)

theorem ce46a4dd045ec0339 : Universal (edge c7b55bc0fca1fa00e) 33 :=
  ScoreSeed.by_scores ([c99f50336dcb28d3c, c0423af6df2a3b404, cf9a993da1c4abe73] : List (Rule (edge c7b55bc0fca1fa00e))).get 33 14 18 (by decide) c02afc26db23a6aec

theorem s48r0t2 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c7b55bc0fca1fa00e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ce46a4dd045ec0339) (by decide)

theorem cd2fb4db7199f79f5 : Universal (edge c0a5a788e80ed2389) 21 :=
  combine_pieces c0a5a788e80ed2389 c6a92c7c1f4829b7d caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @cdb77615468521dfb) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def ce1ce080c5bc5abe3 : Rule (edge c8d5c7f6f49797f90) :=
  labelled_rule c8d5c7f6f49797f90 c506505ea77394bb5 c0a5a788e80ed2389 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cd2fb4db7199f79f5) (by decide) (by decide)

theorem c1aca4d89ef2d4e57 : Universal (edge c8d5c7f6f49797f90) 35 :=
  ScoreSeed.by_scores ([c6e69b867e16007e2, ce1ce080c5bc5abe3, c8d97dd3ee5996556] : List (Rule (edge c8d5c7f6f49797f90))).get 35 15 18 (by decide) c97fe6fed25de450a

theorem s48r1t2 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c8d5c7f6f49797f90 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c1aca4d89ef2d4e57) (by decide)

theorem c54256d4952c75427 : Universal (edge c93450b2c00e664b4) 22 :=
  combine_pieces c93450b2c00e664b4 c315a8b6b41549999 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 6 (by exact @c0ecc4f470963e8b1) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cfe1e95fe239c5755 : Rule (edge cbc4ecf2b150b1c1a) :=
  labelled_rule cbc4ecf2b150b1c1a c506505ea77394bb5 c93450b2c00e664b4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c54256d4952c75427) (by decide) (by decide)

theorem cdecc0d9fa9f5bfb3 : Universal (edge cbc4ecf2b150b1c1a) 37 :=
  ScoreSeed.by_scores ([c03f4e82fda8895c7, cfe1e95fe239c5755, c80aaf4bd02713d9c] : List (Rule (edge cbc4ecf2b150b1c1a))).get 37 16 18 (by decide) c8adb776cc1c6ddd1

theorem s48r2t2 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 2 2) 37 :=
  SingleCatalog.placed _ cbc4ecf2b150b1c1a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cdecc0d9fa9f5bfb3) (by decide)

theorem cf8b67610c040e93a : Universal (edge cf13aedc6a4379da7) 20 :=
  ScoreSeed.by_scores ([c5752657df08593b9, c5999aa0b8dbb34ed, c7eb07ac5edbfc2f7] : List (Rule (edge cf13aedc6a4379da7))).get 20 5 10 (by decide) cdcda70eef9098637

theorem c66507b3d6fde7630 : Universal (edge c3259d8585775b1fa) 20 :=
  combine_pieces c3259d8585775b1fa cf13aedc6a4379da7 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @cf8b67610c040e93a) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c28b4235654debd81 : Rule (edge c3254c01fea9b134a) :=
  labelled_rule c3254c01fea9b134a c506505ea77394bb5 c3259d8585775b1fa ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c66507b3d6fde7630) (by decide) (by decide)

theorem cc91b48f014363001 : Universal (edge c3254c01fea9b134a) 35 :=
  ScoreSeed.by_scores ([c9d85d4a4bf8e1ee1, c28b4235654debd81, c0d8cd75ab3ef6335] : List (Rule (edge c3254c01fea9b134a))).get 35 15 18 (by decide) cc247a09b5e707425

theorem s48r0t3 : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c3254c01fea9b134a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cc91b48f014363001) (by decide)

theorem s48proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c15908ae6848d2539) 12 true r t)
    (29+2*r+2*t+s48cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c15908ae6848d2539) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s48cost r t)
  unfold s48cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s48r0t3 R ht
  exact s48tail r t _ (by omega) (by omega) R ht

noncomputable def s48 : SingleCatalog.Site :=
  ⟨"c16-125423982",c15908ae6848d2539,12,true,s48cost,0,s48cap,fun r t => by exact @s48proved r t⟩

theorem c14b95ab3019d0dca : Universal (edge c8492c28afe909291) 22 :=
  PortOrder.by_crossing ([c15da6c17b3165db8] : List (Rule (edge c8492c28afe909291))).get ([ca06c6796e55016fd] : List (PortOrder.Rule (edge c8492c28afe909291))).get 22 11 (by decide) (by decide) (by decide)

theorem s57tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s57coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c571468d4bae938cb)) (p:=12) (edge c8492c28afe909291) {0} 3 ⟨s57labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c8492c28afe909291) {0} (by exact @c14b95ab3019d0dca)
    (by omega) (by decide) (fun h => by exact @s57pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c35c5734a09608815 : Universal (edge cdae96c7a2a797962) 20 :=
  combine_pieces cdae96c7a2a797962 c4ada01250e64a010 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @cf5e1cd769f34b877) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c34b249cadf9da137 : Rule (edge c571468d4bae938cb) :=
  labelled_rule c571468d4bae938cb c506505ea77394bb5 cdae96c7a2a797962 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c35c5734a09608815) (by decide) (by decide)

theorem c2216d5d6ca9a8f06 : Universal (edge c571468d4bae938cb) 29 :=
  ScoreSeed.by_scores ([c464decb421970678, c34b249cadf9da137] : List (Rule (edge c571468d4bae938cb))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c571468d4bae938cb) (E:=edge c735154308d743422) (by decide) cee37a1d018643c65 (by decide))

theorem s57r0t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c571468d4bae938cb (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c2216d5d6ca9a8f06) (by decide)

def c33c0e275953e3801 : Rule (edge c8236fc4cd02ae94a) :=
  labelled_rule c8236fc4cd02ae94a c506505ea77394bb5 c6bb94ef111c72daa ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c0177cb33eb905420) (by decide) (by decide)

theorem c22b21b0432222763 : Universal (edge c8236fc4cd02ae94a) 22 :=
  by_window ([c33c0e275953e3801, c005c907ccf991ca7] : List (Rule (edge c8236fc4cd02ae94a))).get 22 0 11 (by decide) (by decide)

theorem ceb09aaee115fe2b2 : Universal (edge cfee336bd0c63fa29) 22 :=
  combine_pieces cfee336bd0c63fa29 c8236fc4cd02ae94a ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @c22b21b0432222763) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c038adabff6d3db2e : Rule (edge ca4aba9745515d1ab) :=
  labelled_rule ca4aba9745515d1ab c506505ea77394bb5 cfee336bd0c63fa29 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ceb09aaee115fe2b2) (by decide) (by decide)

theorem c299237b5be1dede3 : Universal (edge ca4aba9745515d1ab) 31 :=
  ScoreSeed.by_scores ([c7ce84cd610d9bacf, c038adabff6d3db2e] : List (Rule (edge ca4aba9745515d1ab))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge ca4aba9745515d1ab) (E:=edge cf26e1e5652dda569) (by decide) c1622588c67741212 (by decide))

theorem s57r1t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 1 0) 31 :=
  SingleCatalog.placed _ ca4aba9745515d1ab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c299237b5be1dede3) (by decide)

theorem c0ed9e45e23e25338 : Universal (edge c429b53aacb435f1f) 22 :=
  by_window ([cce0a5f7c6ce51a0d, c9fe44517c20ee37d] : List (Rule (edge c429b53aacb435f1f))).get 22 0 11 (by decide) (by decide)

theorem c881f2c34aef645d2 : Universal (edge cd612f0c798c07017) 22 :=
  combine_pieces cd612f0c798c07017 c429b53aacb435f1f ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @c0ed9e45e23e25338) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c7de8a6e84e64d842 : Rule (edge c4463991d3b876829) :=
  labelled_rule c4463991d3b876829 c506505ea77394bb5 cd612f0c798c07017 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c881f2c34aef645d2) (by decide) (by decide)

theorem cb0520d482ee838da : Universal (edge c4463991d3b876829) 33 :=
  ScoreSeed.by_scores ([c1bacbab1113256c4, c7de8a6e84e64d842] : List (Rule (edge c4463991d3b876829))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c4463991d3b876829) (E:=edge cb1067a14330626d5) (by decide) c8ec51b31e3aa691a (by decide))

theorem s57r2t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c4463991d3b876829 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cb0520d482ee838da) (by decide)

theorem cb51bd47d95141d4c : Universal (edge c725557365fc08635) 22 :=
  by_window ([cb451293a529fb164, cf7e95f4d511fc612, c43a4df8991b19639] : List (Rule (edge c725557365fc08635))).get 22 0 11 (by decide) (by decide)

theorem c7b871179f7ce20e2 : Universal (edge c8ace52d985731fe5) 22 :=
  combine_pieces c8ace52d985731fe5 c725557365fc08635 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 4 (by exact @cb51bd47d95141d4c) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c4a3047bb809e8aa3 : Rule (edge cdad0c56ae76bfe18) :=
  labelled_rule cdad0c56ae76bfe18 c506505ea77394bb5 c8ace52d985731fe5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7b871179f7ce20e2) (by decide) (by decide)

theorem c4414fee96f3408e4 : Universal (edge cdad0c56ae76bfe18) 35 :=
  ScoreSeed.by_scores ([c6db2858d09af4a98, c4a3047bb809e8aa3] : List (Rule (edge cdad0c56ae76bfe18))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge cdad0c56ae76bfe18) (E:=edge cf319c2063550b2ff) (by decide) c6c21aea0f87e9e97 (by decide))

theorem s57r3t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cdad0c56ae76bfe18 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4414fee96f3408e4) (by decide)

theorem c862d7a9c6580d7be : Universal (edge ccbd46e6f04f1f00e) 25 :=
  by_window ([c2e4b23be24174a01, c5afe2993bd74b76a, c902e04839edc6d6c] : List (Rule (edge ccbd46e6f04f1f00e))).get 25 0 11 (by decide) (by decide)

theorem c94da4bcf255e8c85 : Universal (edge cd749e31e0d1ccba8) 25 :=
  combine_pieces cd749e31e0d1ccba8 ccbd46e6f04f1f00e ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c862d7a9c6580d7be) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c0ba57e8b41ea18cd : Rule (edge c7db409b5a3820516) :=
  labelled_rule c7db409b5a3820516 c506505ea77394bb5 cd749e31e0d1ccba8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c94da4bcf255e8c85) (by decide) (by decide)

def c7e12fa2b74e0e019 : Rule (edge c7db409b5a3820516) :=
  labelled_rule c7db409b5a3820516 c8fc51f7eb37c7936 c8492c28afe909291 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @c14b95ab3019d0dca) (by decide) (by decide)

theorem c911539774256776c : Universal (edge c7db409b5a3820516) 37 :=
  ScoreSeed.by_scores ([c319103a11e0cefeb, c0ba57e8b41ea18cd, c7e12fa2b74e0e019] : List (Rule (edge c7db409b5a3820516))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c7db409b5a3820516) (E:=edge cca76c7e7be90e61c) (by decide) cddc5f93de71f8e96 (by decide))

theorem s57r4t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c7db409b5a3820516 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c911539774256776c) (by decide)

theorem s57r5t0 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 5 0) 40 :=
  SingleCatalog.placed _ cc091b0f0f4f4b4af (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c547f3dd5376a7f87) (by decide)

theorem c0b26e9c775be4ae7 : Universal (edge ca8b370caa6ac1dab) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca8b370caa6ac1dab))).get ([cf1a2eef2fe593f91, c2b60eb1920776527, c36c67707d93ec1e2] : List (PortOrder.Rule (edge ca8b370caa6ac1dab))).get 39 19 (by decide) (by decide) (by decide)

theorem s57r4t1 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 4 1) 39 :=
  SingleCatalog.placed _ ca8b370caa6ac1dab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c0b26e9c775be4ae7) (by decide)

theorem s57proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true r t)
    (29+2*r+2*t+s57cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c571468d4bae938cb) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s57cost r t)
  unfold s57cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s57r0t3 R ht
  exact s57tail r t _ (by omega) (by omega) R ht

noncomputable def s57 : SingleCatalog.Site :=
  ⟨"c16-133620822",c571468d4bae938cb,12,true,s57cost,1,s57cap,fun r t => by exact @s57proved r t⟩

def ce2fe707b42be92e7 : Rule (edge c1506fa25ce83e12d) :=
  labelled_rule c1506fa25ce83e12d c506505ea77394bb5 c8842a89c803bf035 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c6ba067a90a0a85a0) (by decide) (by decide)

theorem c6bfa8a72184e20f4 : Universal (edge c1506fa25ce83e12d) 22 :=
  by_window ([ce2fe707b42be92e7, ca9e7a6e5032ed3c7] : List (Rule (edge c1506fa25ce83e12d))).get 22 0 11 (by decide) (by decide)

theorem s59tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s59coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c33015439cdc035d6)) (p:=12) (edge c1506fa25ce83e12d) {0} 3 ⟨s59labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c1506fa25ce83e12d) {0} (by exact @c6bfa8a72184e20f4)
    (by omega) (by decide) (fun h => by exact @s59pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c1be5c65d12f521a8 : Universal (edge c4417c4a77838879b) 22 :=
  combine_pieces c4417c4a77838879b c0b26b12677e77dd0 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @ce2955aa520e732b5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1202f0eb462b9309 : Rule (edge c33015439cdc035d6) :=
  labelled_rule c33015439cdc035d6 c506505ea77394bb5 c4417c4a77838879b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c1be5c65d12f521a8) (by decide) (by decide)

def cc3c659903628009a : Rule (edge c33015439cdc035d6) :=
  labelled_rule c33015439cdc035d6 c6908af8c87dfe9b6 c4ada01250e64a010 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @cf5e1cd769f34b877) (by decide) (by decide)

theorem c705f1335ad56a6b2 : Universal (edge c33015439cdc035d6) 29 :=
  ScoreSeed.by_scores ([cb71c9239b0796ff7, c1202f0eb462b9309, cc3c659903628009a] : List (Rule (edge c33015439cdc035d6))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c33015439cdc035d6) (E:=edge ce203a2a17bb46daf) (by decide) c8a0d1efd89dc6b54 (by decide))

theorem s59r0t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c33015439cdc035d6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c705f1335ad56a6b2) (by decide)

theorem cee98f012b0fdc624 : Universal (edge ce8ee1637d74c74bf) 16 :=
  by_window ([cc3604473bf15512c, cc06f1dcfbbc56ea0, cc6abf8bf762dd0f6] : List (Rule (edge ce8ee1637d74c74bf))).get 16 0 8 (by decide) (by decide)

theorem cdd67a41a40f0bbdb : Universal (edge cd3f92f77d222fa53) 16 :=
  combine_pieces cd3f92f77d222fa53 ce8ee1637d74c74bf c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @cee98f012b0fdc624) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3b226e759310d567 : Rule (edge c818acbd635722e9c) :=
  labelled_rule c818acbd635722e9c c506505ea77394bb5 cd3f92f77d222fa53 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cdd67a41a40f0bbdb) (by decide) (by decide)

theorem ced8b2db81af4d713 : Universal (edge c818acbd635722e9c) 24 :=
  by_window ([c3b226e759310d567, c2aadc8565e972b61] : List (Rule (edge c818acbd635722e9c))).get 24 0 12 (by decide) (by decide)

theorem c73fd88ae51b50418 : Universal (edge cfb8b35d3158463f1) 24 :=
  combine_pieces cfb8b35d3158463f1 c818acbd635722e9c c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @ced8b2db81af4d713) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c515b4966cca42db1 : Rule (edge c64b5383f07ca7d80) :=
  labelled_rule c64b5383f07ca7d80 c506505ea77394bb5 cfb8b35d3158463f1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c73fd88ae51b50418) (by decide) (by decide)

def c8fe21bae26d87c98 : Rule (edge c64b5383f07ca7d80) :=
  labelled_rule c64b5383f07ca7d80 c6908af8c87dfe9b6 c8236fc4cd02ae94a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c22b21b0432222763) (by decide) (by decide)

theorem cd26cc21621f5210a : Universal (edge c64b5383f07ca7d80) 31 :=
  ScoreSeed.by_scores ([c2ca89c7c93033264, c515b4966cca42db1, c8fe21bae26d87c98] : List (Rule (edge c64b5383f07ca7d80))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge c64b5383f07ca7d80) (E:=edge c44f9b11cbe6d4862) (by decide) ce6ac31915ffd772c (by decide))

theorem s59r1t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c64b5383f07ca7d80 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cd26cc21621f5210a) (by decide)

def cee12fc939b8acdc3 : Rule (edge ce98c9f71cdaec008) :=
  labelled_rule ce98c9f71cdaec008 c506505ea77394bb5 c7c1b32015da8bc60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c6a38b1f2d13b7d44) (by decide) (by decide)

theorem ccb23c0ef6cbc6a52 : Universal (edge ce98c9f71cdaec008) 24 :=
  by_window ([ce0677964f59e7645, cee12fc939b8acdc3] : List (Rule (edge ce98c9f71cdaec008))).get 24 0 12 (by decide) (by decide)

theorem c13d4cd3b8d92f31e : Universal (edge c2965e0c6eaf199ce) 24 :=
  combine_pieces c2965e0c6eaf199ce ce98c9f71cdaec008 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @ccb23c0ef6cbc6a52) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc694f2bdc771c3cf : Rule (edge c8fb28ac1907432be) :=
  labelled_rule c8fb28ac1907432be c506505ea77394bb5 c2965e0c6eaf199ce ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c13d4cd3b8d92f31e) (by decide) (by decide)

def c0c6abf8c9c2fc789 : Rule (edge c8fb28ac1907432be) :=
  labelled_rule c8fb28ac1907432be c6908af8c87dfe9b6 c429b53aacb435f1f ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c0ed9e45e23e25338) (by decide) (by decide)

theorem c16e723f762c07b93 : Universal (edge c8fb28ac1907432be) 33 :=
  ScoreSeed.by_scores ([c668fbb939af4e5fb, cc694f2bdc771c3cf, c0c6abf8c9c2fc789] : List (Rule (edge c8fb28ac1907432be))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c8fb28ac1907432be) (E:=edge c643706ed88119983) (by decide) c23bc72456f6032a4 (by decide))

theorem s59r2t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c8fb28ac1907432be (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c16e723f762c07b93) (by decide)

theorem c9a29ab8ebcd4b4de : Universal (edge c13fba1681a8281fe) 24 :=
  by_window ([c0f4a9e05dc79f0f0, c805ebdd894fda576, c8819cc11232c5e04] : List (Rule (edge c13fba1681a8281fe))).get 24 0 12 (by decide) (by decide)

theorem c22b9e6e7d133e17e : Universal (edge cbe20e252cb0d5c89) 24 :=
  combine_pieces cbe20e252cb0d5c89 c13fba1681a8281fe c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @c9a29ab8ebcd4b4de) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ccb8c931f1b58e5cb : Rule (edge c06585c6fde28828a) :=
  labelled_rule c06585c6fde28828a c506505ea77394bb5 cbe20e252cb0d5c89 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c22b9e6e7d133e17e) (by decide) (by decide)

def c504bee50340d1707 : Rule (edge c06585c6fde28828a) :=
  labelled_rule c06585c6fde28828a c6908af8c87dfe9b6 c725557365fc08635 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @cb51bd47d95141d4c) (by decide) (by decide)

theorem cd774dfb1b85453e2 : Universal (edge c06585c6fde28828a) 35 :=
  ScoreSeed.by_scores ([cd853652344714e11, ccb8c931f1b58e5cb, c504bee50340d1707] : List (Rule (edge c06585c6fde28828a))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge c06585c6fde28828a) (E:=edge cce7c5bffe7ea80cf) (by decide) cec9537dcd718c711 (by decide))

theorem s59r3t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c06585c6fde28828a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cd774dfb1b85453e2) (by decide)

theorem s59r4t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 4 0) 38 :=
  SingleCatalog.placed _ c857cb926cca15804 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c77edf5a39bfa3d22) (by decide)

theorem s59r5t0 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 5 0) 40 :=
  SingleCatalog.placed _ c2c259186e4a12b08 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c72927182e120cb00) (by decide)

def cbb9269784281edd1 : Rule (edge cd54bb3a8e6789bc9) :=
  labelled_rule cd54bb3a8e6789bc9 c333a878e83ea8d96 ce493f5b65ae6ef5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @cd802898993795722) (by decide) (by decide)

theorem c0b09f5a5604f5251 : Universal (edge c5d4b582413e8cb4c) 16 :=
  combine_pieces c5d4b582413e8cb4c cfad0b32d153015d7 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 2 (by exact @cd0c98812c08ccb3a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce0d89a21f9615401 : Rule (edge cd54bb3a8e6789bc9) :=
  labelled_rule cd54bb3a8e6789bc9 c506505ea77394bb5 c5d4b582413e8cb4c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c0b09f5a5604f5251) (by decide) (by decide)

theorem c3a51718971598b0e : Universal (edge cd54bb3a8e6789bc9) 22 :=
  ScoreSeed.by_scores ([c3daf32b98ee9b827, cbb9269784281edd1, ce0d89a21f9615401] : List (Rule (edge cd54bb3a8e6789bc9))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge cd54bb3a8e6789bc9) (E:=edge c9b9e44c7b551d48d) (by decide) cbebb9a7a7fda8289 (by decide))

theorem c54aeef1757ffb26b : Universal (edge cd4cf8fd2a084e152) 22 :=
  combine_pieces cd4cf8fd2a084e152 cd54bb3a8e6789bc9 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 2 (by exact @c3a51718971598b0e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce1d01f7045dc1e1d : Rule (edge c69ac80ed290e1035) :=
  labelled_rule c69ac80ed290e1035 c506505ea77394bb5 cd4cf8fd2a084e152 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c54aeef1757ffb26b) (by decide) (by decide)

theorem cd0b43f104f3638cd : Universal (edge c74980c6c5e72395b) 21 :=
  ScoreSeed.by_scores ([c013e568af75c28cc, c9534a78ae74206eb, c763f6bea64e32bea] : List (Rule (edge c74980c6c5e72395b))).get 21 8 10 (by decide) c14f447736b825826

def cf3a28031bd577361 : Rule (edge c69ac80ed290e1035) :=
  labelled_rule c69ac80ed290e1035 c6908af8c87dfe9b6 c74980c6c5e72395b ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 21 (by exact @cad6b16d14ebaaee9) (by exact @cd0b43f104f3638cd) (by decide) (by decide)

theorem c580ec076438c85a5 : Universal (edge c69ac80ed290e1035) 31 :=
  ScoreSeed.by_scores ([c04bede3c749b69df, ce1d01f7045dc1e1d, cf3a28031bd577361] : List (Rule (edge c69ac80ed290e1035))).get 31 14 20 (by decide) c7a2c6cbc9c6d65e5

theorem s59r0t1 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c69ac80ed290e1035 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c580ec076438c85a5) (by decide)

def cfbe9347a72e4c085 : Rule (edge c2600935a34ed52d8) :=
  labelled_rule c2600935a34ed52d8 c4038fb9b25c265fd ce493f5b65ae6ef5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @cd802898993795722) (by decide) (by decide)

def cc640bf7874a22281 : Rule (edge c2600935a34ed52d8) :=
  labelled_rule c2600935a34ed52d8 c506505ea77394bb5 cdd919a932ff5f2e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cec5b2c1e2b250f1c) (by decide) (by decide)

theorem cb2e648b76faca14c : Universal (edge c2600935a34ed52d8) 24 :=
  by_window ([cfbe9347a72e4c085, cc640bf7874a22281] : List (Rule (edge c2600935a34ed52d8))).get 24 0 12 (by decide) (by decide)

theorem cdb512dba5279baa8 : Universal (edge c0e90b5057f4cbaf5) 24 :=
  combine_pieces c0e90b5057f4cbaf5 c2600935a34ed52d8 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @cb2e648b76faca14c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c0446ef191e3119ac : Rule (edge cf27178c9514f53ca) :=
  labelled_rule cf27178c9514f53ca c506505ea77394bb5 c0e90b5057f4cbaf5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cdb512dba5279baa8) (by decide) (by decide)

theorem c4c55101b10c11233 : Universal (edge cd0863b6e06ca0d03) 22 :=
  by_window ([c78b3bad4df330d79, c528fbbe1da97990e] : List (Rule (edge cd0863b6e06ca0d03))).get 22 0 11 (by decide) (by decide)

def ca72f3ca1a00721aa : Rule (edge cf27178c9514f53ca) :=
  labelled_rule cf27178c9514f53ca c6908af8c87dfe9b6 cd0863b6e06ca0d03 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c4c55101b10c11233) (by decide) (by decide)

theorem c56140a64f93ae078 : Universal (edge cf27178c9514f53ca) 33 :=
  ScoreSeed.by_scores ([c6de0d0265f23fd45, c0446ef191e3119ac, ca72f3ca1a00721aa] : List (Rule (edge cf27178c9514f53ca))).get 33 15 21 (by decide) c32ba3fd3d997b828

theorem s59r1t1 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cf27178c9514f53ca (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c56140a64f93ae078) (by decide)

def c89c838be3e863cec : Rule (edge c471afcd4a251f62b) :=
  labelled_rule c471afcd4a251f62b c23c160a343dda29e ce493f5b65ae6ef5d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @cd802898993795722) (by decide) (by decide)

def ce64cc82972127408 : Rule (edge c471afcd4a251f62b) :=
  labelled_rule c471afcd4a251f62b c506505ea77394bb5 c9c53db6227106d60 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cda688529b0455804) (by decide) (by decide)

theorem cc52f608744b11a3d : Universal (edge c471afcd4a251f62b) 24 :=
  by_window ([c89c838be3e863cec, ce64cc82972127408, c314aee9a2651eb59] : List (Rule (edge c471afcd4a251f62b))).get 24 0 12 (by decide) (by decide)

theorem c5154b4722d31035b : Universal (edge cf9a975b682bee8b9) 24 :=
  combine_pieces cf9a975b682bee8b9 c471afcd4a251f62b c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @cc52f608744b11a3d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7a0fde1dd88660a9 : Rule (edge cc1537c63e42de6bf) :=
  labelled_rule cc1537c63e42de6bf c506505ea77394bb5 cf9a975b682bee8b9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c5154b4722d31035b) (by decide) (by decide)

theorem ca1c44fac5f4fc483 : Universal (edge c2f64fb9866d9ceb9) 22 :=
  by_window ([c698d22559a5f33f6, ce891ca958100c0f2] : List (Rule (edge c2f64fb9866d9ceb9))).get 22 0 11 (by decide) (by decide)

def c35be27bfb2991c73 : Rule (edge cc1537c63e42de6bf) :=
  labelled_rule cc1537c63e42de6bf c6908af8c87dfe9b6 c2f64fb9866d9ceb9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @ca1c44fac5f4fc483) (by decide) (by decide)

theorem c633c3a97569a6fbc : Universal (edge cc1537c63e42de6bf) 35 :=
  ScoreSeed.by_scores ([cc54bc1ce844fd26f, c7a0fde1dd88660a9, c35be27bfb2991c73] : List (Rule (edge cc1537c63e42de6bf))).get 35 16 21 (by decide) c0e0e4328a7f3167d

theorem s59r2t1 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 2 1) 35 :=
  SingleCatalog.placed _ cc1537c63e42de6bf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c633c3a97569a6fbc) (by decide)

theorem s59r3t1 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 3 1) 38 :=
  SingleCatalog.placed _ c7830f5e0d1378aad (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c66e814a768393714) (by decide)

theorem c6cb8cd9a2b0d9c18 : Universal (edge c316d1012ffb7561b) 12 :=
  LeafCertificates.relabel c316d1012ffb7561b c8842a89c803bf035 ([0, 1, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @c6ba067a90a0a85a0) (by decide)

def cd6cbbba8fd814e92 : Rule (edge c6bde2a3c2f7292dd) :=
  labelled_rule c6bde2a3c2f7292dd c333a878e83ea8d96 c316d1012ffb7561b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c6cb8cd9a2b0d9c18) (by decide) (by decide)

def c2340110243582d9a : Rule (edge c6bde2a3c2f7292dd) :=
  labelled_rule c6bde2a3c2f7292dd c506505ea77394bb5 c015878b8ca48bf95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c11ec9d8d294a4c1d) (by decide) (by decide)

theorem c59982418287f97d0 : Universal (edge c6bde2a3c2f7292dd) 23 :=
  ScoreSeed.by_scores ([ca8997081511104ab, cd6cbbba8fd814e92, c2340110243582d9a] : List (Rule (edge c6bde2a3c2f7292dd))).get 23 9 11 (by decide) cca4ce3fc58d2fed5

theorem c0704c21247bd12a7 : Universal (edge c325da42f1bdd07ed) 23 :=
  combine_pieces c325da42f1bdd07ed c6bde2a3c2f7292dd c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 2 (by exact @c59982418287f97d0) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cbd6260803e7898ac : Rule (edge c07170a50c7c2d57b) :=
  labelled_rule c07170a50c7c2d57b c506505ea77394bb5 c325da42f1bdd07ed ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c0704c21247bd12a7) (by decide) (by decide)

theorem c63daf77aa1312187 : Universal (edge c07170a50c7c2d57b) 33 :=
  PortOrder.by_crossing ([cbd6260803e7898ac] : List (Rule (edge c07170a50c7c2d57b))).get ([c9eb9221d204386ef, cda602f5ea167220b] : List (PortOrder.Rule (edge c07170a50c7c2d57b))).get 33 16 (by decide) (by decide) (by decide)

theorem s59r0t2 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c07170a50c7c2d57b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c63daf77aa1312187) (by decide)

def c0330ad94454db09e : Rule (edge ce0c1e35d28a8c58a) :=
  labelled_rule ce0c1e35d28a8c58a c4038fb9b25c265fd c316d1012ffb7561b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c6cb8cd9a2b0d9c18) (by decide) (by decide)

def c2ae4fb109b7f75cd : Rule (edge ce0c1e35d28a8c58a) :=
  labelled_rule ce0c1e35d28a8c58a c506505ea77394bb5 cb4130642034b2f0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce11f8f2efaf507fd) (by decide) (by decide)

theorem c99a24a284deff5a5 : Universal (edge ce0c1e35d28a8c58a) 24 :=
  by_window ([c0330ad94454db09e, c2ae4fb109b7f75cd] : List (Rule (edge ce0c1e35d28a8c58a))).get 24 0 12 (by decide) (by decide)

theorem cec0cfa06be712fa0 : Universal (edge c59127eaee747d23b) 24 :=
  combine_pieces c59127eaee747d23b ce0c1e35d28a8c58a c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @c99a24a284deff5a5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cbe27c93a1ceb7a79 : Rule (edge c70f3e1e20959581e) :=
  labelled_rule c70f3e1e20959581e c506505ea77394bb5 c59127eaee747d23b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cec0cfa06be712fa0) (by decide) (by decide)

theorem c7b09bf536f5a009f : Universal (edge c70f3e1e20959581e) 35 :=
  PortOrder.by_crossing ([cbe27c93a1ceb7a79] : List (Rule (edge c70f3e1e20959581e))).get ([c0628405c6bac6eaf, ccccf285307bdc2f8] : List (PortOrder.Rule (edge c70f3e1e20959581e))).get 35 17 (by decide) (by decide) (by decide)

theorem s59r1t2 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c70f3e1e20959581e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c7b09bf536f5a009f) (by decide)

def c27ce74149e3de9de : Rule (edge cb21d5e5fc5b7a70c) :=
  labelled_rule cb21d5e5fc5b7a70c c333a878e83ea8d96 c0bd5df2611a845b2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c110d0d152ad77561) (by decide) (by decide)

def cd286ab561cd1a2d0 : Rule (edge c6649d0dbf2d7e9fd) :=
  labelled_rule c6649d0dbf2d7e9fd c506505ea77394bb5 cfd88a044103c0d8e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c6c45ba1c0c49593f) (by decide) (by decide)

theorem ca5423931bcc215df : Universal (edge c6649d0dbf2d7e9fd) 20 :=
  by_window ([c58e667285fa5d961, cd286ab561cd1a2d0, cb3b6d9dea65dc5f1] : List (Rule (edge c6649d0dbf2d7e9fd))).get 20 0 9 (by decide) (by decide)

theorem c1b8b357c8918693d : Universal (edge ced95dc631f2440c9) 20 :=
  combine_pieces ced95dc631f2440c9 c6649d0dbf2d7e9fd c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @ca5423931bcc215df) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7cf1b6b3b109dda2 : Rule (edge cb21d5e5fc5b7a70c) :=
  labelled_rule cb21d5e5fc5b7a70c c506505ea77394bb5 ced95dc631f2440c9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1b8b357c8918693d) (by decide) (by decide)

theorem c077c84dd5f7ef5fb : Universal (edge cb21d5e5fc5b7a70c) 24 :=
  by_window ([c27ce74149e3de9de, c7cf1b6b3b109dda2] : List (Rule (edge cb21d5e5fc5b7a70c))).get 24 0 12 (by decide) (by decide)

theorem caa5e7d483d437b65 : Universal (edge c72a599973051d2ac) 24 :=
  combine_pieces c72a599973051d2ac cb21d5e5fc5b7a70c c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    24 2 (by exact @c077c84dd5f7ef5fb) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c53834d311aa21c3f : Rule (edge cb94126345cb9324c) :=
  labelled_rule cb94126345cb9324c c506505ea77394bb5 c72a599973051d2ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @caa5e7d483d437b65) (by decide) (by decide)

theorem ccc5dc1fc497b9800 : Universal (edge cb94126345cb9324c) 35 :=
  PortOrder.by_crossing ([c53834d311aa21c3f] : List (Rule (edge cb94126345cb9324c))).get ([c460d90e1d0b7ad57, ccc7d2727c098cb00] : List (PortOrder.Rule (edge cb94126345cb9324c))).get 35 17 (by decide) (by decide) (by decide)

theorem s59r0t3 : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true 0 3) 35 :=
  SingleCatalog.placed _ cb94126345cb9324c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @ccc5dc1fc497b9800) (by decide)

theorem s59proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c33015439cdc035d6) 12 true r t)
    (29+2*r+2*t+s59cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c33015439cdc035d6) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s59cost r t)
  unfold s59cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r1t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s59r0t3 R ht
  exact s59tail r t _ (by omega) (by omega) R ht

noncomputable def s59 : SingleCatalog.Site :=
  ⟨"c16-133620870",c33015439cdc035d6,12,true,s59cost,1,s59cap,fun r t => by exact @s59proved r t⟩

theorem caa9418b778b1ebda : Universal (edge ce15ebf8e401e1bbc) 24 :=
  by_window ([cfcd5ac77637edfe1, ca535ecac46ef31c3] : List (Rule (edge ce15ebf8e401e1bbc))).get 24 0 9 (by decide) (by decide)

def c1005974895b0e11e : Rule (edge c79677b27499b2297) :=
  labelled_rule c79677b27499b2297 c506505ea77394bb5 cbc8e57ea2375147b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7af2129aca302591) (by decide) (by decide)

theorem ccc7da02a933d4091 : Universal (edge c79677b27499b2297) 26 :=
  by_window ([c6d8b8571ff6f8d2d, c1005974895b0e11e] : List (Rule (edge c79677b27499b2297))).get 26 0 10 (by decide) (by decide)

def cbe63dfbfa9068819 : Rule (edge ca2f9fbef2cd0f4d3) :=
  labelled_rule ca2f9fbef2cd0f4d3 c506505ea77394bb5 c5905dfd0a9b926a3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c9a55e2cdd6bf1ce9) (by decide) (by decide)

theorem c7a27a00203a7329d : Universal (edge ca2f9fbef2cd0f4d3) 28 :=
  by_window ([c2577d4c95bbce35f, cbe63dfbfa9068819] : List (Rule (edge ca2f9fbef2cd0f4d3))).get 28 0 12 (by decide) (by decide)

def cb4c7d068eb56f9d4 : Rule (edge c27ff609500651ef5) :=
  labelled_rule c27ff609500651ef5 c506505ea77394bb5 c2f8758de8c8fadb9 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ce5f491fe85f9737e) (by decide) (by decide)

theorem c914d57f24940c525 : Universal (edge c27ff609500651ef5) 30 :=
  by_window ([cb4c7d068eb56f9d4, c5e917fa54152d511] : List (Rule (edge c27ff609500651ef5))).get 30 0 13 (by decide) (by decide)

def c674e0abf95ed9f1d : Rule (edge ce00bde5f9608d675) :=
  labelled_rule ce00bde5f9608d675 c506505ea77394bb5 cb6403bcbc8d5d883 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cde910f8da6c509bc) (by decide) (by decide)

theorem c416f057906626842 : Universal (edge ce00bde5f9608d675) 32 :=
  by_window ([c674e0abf95ed9f1d, ca4a59320032ae8c1] : List (Rule (edge ce00bde5f9608d675))).get 32 0 13 (by decide) (by decide)

theorem s77pruned (j e : ℕ) (small : 12+j<17) (enough : s77coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cb61964e59cc8436a) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce15ebf8e401e1bbc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @caa9418b778b1ebda) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c79677b27499b2297 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ccc7da02a933d4091) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2f9fbef2cd0f4d3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c7a27a00203a7329d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c27ff609500651ef5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c914d57f24940c525) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce00bde5f9608d675 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c416f057906626842) (by omega)

theorem s77tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s77coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c5770d85371a43c8d) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c5770d85371a43c8d)) (p:=9) (edge cb61964e59cc8436a) {0} 3 ⟨s77labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge cb61964e59cc8436a) {0} (by exact @c78b130696c530176)
    (by omega) (by decide) (fun h => by exact @s77pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c63408e417cfb5351 : Rule (edge c5f84e667037c14b3) :=
  labelled_rule c5f84e667037c14b3 c506505ea77394bb5 c2e68e38de8f71760 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cc5e80378ede14e11) (by decide) (by decide)

theorem c4c4c5bbcb3327d82 : Universal (edge c5f84e667037c14b3) 24 :=
  by_window ([c58be28693177880f, c9db1f3e5c962c2a7, c63408e417cfb5351] : List (Rule (edge c5f84e667037c14b3))).get 24 0 11 (by decide) (by decide)

def c55f9409566422593 : Rule (edge c5770d85371a43c8d) :=
  labelled_rule c5770d85371a43c8d c506505ea77394bb5 c5f84e667037c14b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c4c4c5bbcb3327d82) (by decide) (by decide)

theorem c510574d10c377d33 : Universal (edge c5770d85371a43c8d) 29 :=
  by_window ([c2e6a51001f07eb16, c55f9409566422593] : List (Rule (edge c5770d85371a43c8d))).get 29 0 14 (by decide) (by decide)

theorem s77r0t0 : Universal (PendantPivot.Growth (edge c5770d85371a43c8d) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c5770d85371a43c8d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c510574d10c377d33) (by decide)

theorem c34d3659d34917960 : Universal (edge c1dbac9975dcf4df6) 23 :=
  by_window ([cd4293212f6eea4bd, cf02775137c117247, c08ce969d04a09e35] : List (Rule (edge c1dbac9975dcf4df6))).get 23 2 9 (by decide) (by decide)

def c69e3e82c23e720af : Rule (edge c78b625f19ebd75a7) :=
  labelled_rule c78b625f19ebd75a7 c506505ea77394bb5 c1dbac9975dcf4df6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c34d3659d34917960) (by decide) (by decide)

theorem c31893e0f63623da9 : Universal (edge c78b625f19ebd75a7) 26 :=
  by_window ([c86834fff6c9e3c6e, cf2d381033a79e799, c69e3e82c23e720af] : List (Rule (edge c78b625f19ebd75a7))).get 26 0 11 (by decide) (by decide)

def c2b018ddad35233eb : Rule (edge cc4c396df92b1810a) :=
  labelled_rule cc4c396df92b1810a c506505ea77394bb5 c78b625f19ebd75a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c31893e0f63623da9) (by decide) (by decide)

theorem ca7fb26968997dbeb : Universal (edge cc4c396df92b1810a) 31 :=
  by_window ([c652dda47234d873d, c2b018ddad35233eb, c043ccbdd69c4c78c] : List (Rule (edge cc4c396df92b1810a))).get 31 0 13 (by decide) (by decide)

theorem s77r1t0 : Universal (PendantPivot.Growth (edge c5770d85371a43c8d) 9 true 1 0) 31 :=
  SingleCatalog.placed _ cc4c396df92b1810a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ca7fb26968997dbeb) (by decide)

theorem s77proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c5770d85371a43c8d) 9 true r t)
    (29+2*r+2*t+s77cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c5770d85371a43c8d) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s77cost r t)
  unfold s77cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s77r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s77r1t0 R ht
  exact s77tail r t _ (by omega) (by omega) R ht

noncomputable def s77 : SingleCatalog.Site :=
  ⟨"c16-224002106",c5770d85371a43c8d,9,true,s77cost,0,s77cap,fun r t => by exact @s77proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

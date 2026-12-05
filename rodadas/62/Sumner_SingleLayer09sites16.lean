import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x10
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x08
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x01
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x06
import Sumner_SingleLayer04x08
import Sumner_SingleLayer04x09
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x03
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x03
import Sumner_SingleLayer06x04
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s10tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s10coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6a2505fd8347b53d)) (p:=6) (edge cdc72c5d2f5cf6419) {1} 3 ⟨s10labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cdc72c5d2f5cf6419) {1} (by exact @ccd996646cabe4c4b)
    (by omega) (by decide) (fun h => by exact @s10pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s10proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true r t)
    (29+2*r+2*t+s10cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s10cost r t)
  unfold s10cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s10r0t2 R ht
  exact s10tail r t _ (by omega) (by omega) R ht

noncomputable def s10 : SingleCatalog.Site :=
  ⟨"c16-028560323",c6a2505fd8347b53d,6,true,s10cost,0,s10cap,fun r t => by exact @s10proved r t⟩

theorem s20tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s20coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c1bffbaa4fe1b7989)) (p:=2) (edge c711bdb2353d34815) {1} 3 ⟨s20labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c711bdb2353d34815) {1} (by exact @c9bd0d696e64a108c)
    (by omega) (by decide) (fun h => by exact @s20pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cb846ef1834517c93 : Universal (edge c1bffbaa4fe1b7989) 29 :=
  ScoreSeed.by_scores ([ccaadeeaf17367918, ce4473437bf438e05] : List (Rule (edge c1bffbaa4fe1b7989))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c1bffbaa4fe1b7989) (E:=edge c9553230f8c92942e) (by decide) cdbde895297616155 (by decide))

theorem s20r0t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 0 0) 29 :=
  SingleCatalog.placed _ c1bffbaa4fe1b7989 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb846ef1834517c93) (by decide)

theorem c3d396cd05cae53e9 : Universal (edge c921f3a1d866042af) 31 :=
  ScoreSeed.by_scores ([c5e6a3781b0f5eae8, cac9548d3c95451ab, c12372d19f86671ae] : List (Rule (edge c921f3a1d866042af))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c921f3a1d866042af) (E:=edge c68c0cb0598bb77c6) (by decide) c3cc2a15d1e593b31 (by decide))

theorem s20r1t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 1 0) 31 :=
  SingleCatalog.placed _ c921f3a1d866042af (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c3d396cd05cae53e9) (by decide)

theorem cad40b9d4c8a7fe72 : Universal (edge c32e3075a1266b51a) 18 :=
  combine_pieces c32e3075a1266b51a cdb988f8beddd5e25 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    18 2 (by exact @c11a0fc987dbad11d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ceabab7f92cd47b2a : Rule (edge cfd6ba7c0b1f956ee) :=
  labelled_rule cfd6ba7c0b1f956ee c506505ea77394bb5 c32e3075a1266b51a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cad40b9d4c8a7fe72) (by decide) (by decide)

theorem c848224263331d0e3 : Universal (edge cfd6ba7c0b1f956ee) 24 :=
  by_window ([c62c09626df09b214, ceabab7f92cd47b2a] : List (Rule (edge cfd6ba7c0b1f956ee))).get 24 0 12 (by decide) (by decide)

theorem c1dc4c6da8606a958 : Universal (edge c6af81036cf9cb743) 24 :=
  combine_pieces c6af81036cf9cb743 cfd6ba7c0b1f956ee ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13]).get
    24 4 (by exact @c848224263331d0e3) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c2c692ae392c14a7e : Rule (edge ce775d34d86a7d4e6) :=
  labelled_rule ce775d34d86a7d4e6 c506505ea77394bb5 c6af81036cf9cb743 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c1dc4c6da8606a958) (by decide) (by decide)

theorem cfb3f40befcf0cb49 : Universal (edge ce775d34d86a7d4e6) 33 :=
  ScoreSeed.by_scores ([c302068b8ede6e9ea, c2c692ae392c14a7e, cd097dd01058ad77a] : List (Rule (edge ce775d34d86a7d4e6))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge ce775d34d86a7d4e6) (E:=edge cb7c557f1e47e421c) (by decide) c1874d582669fa181 (by decide))

theorem s20r2t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 2 0) 33 :=
  SingleCatalog.placed _ ce775d34d86a7d4e6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cfb3f40befcf0cb49) (by decide)

def cbc69d437a0308708 : Rule (edge cbf91adc4e0044406) :=
  labelled_rule cbf91adc4e0044406 c506505ea77394bb5 c850c0a75d6a7befe ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ce0d2a2fbba2076d5) (by decide) (by decide)

theorem c1130a33fb3eb8bfd : Universal (edge cbf91adc4e0044406) 35 :=
  ScoreSeed.by_scores ([cf9fb3a3f911187ce, cbc69d437a0308708, cb525176548d9bb3f] : List (Rule (edge cbf91adc4e0044406))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge cbf91adc4e0044406) (E:=edge cb8d5269c14e2f575) (by decide) c4b121694715db1b3 (by decide))

theorem s20r3t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 3 0) 35 :=
  SingleCatalog.placed _ cbf91adc4e0044406 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1130a33fb3eb8bfd) (by decide)

theorem c61faf2482a1c3e69 : Universal (edge c4a9097f522029d87) 27 :=
  combine_pieces c4a9097f522029d87 cbafae4f2c228a9ec ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 4 (by exact @c59d6e95759529e90) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c5552fd0727d06ea1 : Rule (edge cfd639a2d022786ed) :=
  labelled_rule cfd639a2d022786ed c506505ea77394bb5 c4a9097f522029d87 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c61faf2482a1c3e69) (by decide) (by decide)

theorem ce1770241f8b513f5 : Universal (edge cfd639a2d022786ed) 37 :=
  ScoreSeed.by_scores ([c6661322e0f4c9cee, c5552fd0727d06ea1, c075a0fe3d11381ff] : List (Rule (edge cfd639a2d022786ed))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge cfd639a2d022786ed) (E:=edge c4632f4104fdece77) (by decide) ca2c35bb98f106125 (by decide))

theorem s20r4t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true 4 0) 37 :=
  SingleCatalog.placed _ cfd639a2d022786ed (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce1770241f8b513f5) (by decide)

theorem s20proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true r t)
    (29+2*r+2*t+s20cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 2 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s20cost r t)
  unfold s20cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s20r0t2 R ht
  exact s20tail r t _ (by omega) (by omega) R ht

noncomputable def s20 : SingleCatalog.Site :=
  ⟨"c16-028564460",c1bffbaa4fe1b7989,2,true,s20cost,0,s20cap,fun r t => by exact @s20proved r t⟩

theorem s21tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s21coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c1bffbaa4fe1b7989)) (p:=6) (edge c711bdb2353d34815) {1} 3 ⟨s21labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c711bdb2353d34815) {1} (by exact @c9bd0d696e64a108c)
    (by omega) (by decide) (fun h => by exact @s21pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s21r0t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c1bffbaa4fe1b7989 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @cb846ef1834517c93) (by decide)

theorem s21r1t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c921f3a1d866042af (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c3d396cd05cae53e9) (by decide)

theorem s21r2t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 2 0) 33 :=
  SingleCatalog.placed _ ce775d34d86a7d4e6 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cfb3f40befcf0cb49) (by decide)

theorem s21r3t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 3 0) 35 :=
  SingleCatalog.placed _ cbf91adc4e0044406 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1130a33fb3eb8bfd) (by decide)

theorem s21r4t0 : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true 4 0) 37 :=
  SingleCatalog.placed _ cfd639a2d022786ed (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce1770241f8b513f5) (by decide)

theorem s21proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true r t)
    (29+2*r+2*t+s21cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c1bffbaa4fe1b7989) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s21cost r t)
  unfold s21cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s21r0t2 R ht
  exact s21tail r t _ (by omega) (by omega) R ht

noncomputable def s21 : SingleCatalog.Site :=
  ⟨"c16-028564460",c1bffbaa4fe1b7989,6,true,s21cost,0,s21cap,fun r t => by exact @s21proved r t⟩

theorem c5b23d83f11fc551e : Universal (edge cd5242a80cee68137) 24 := by
  intro V _ R law room; exact single c38e789dd29c4b53e R law (by change 24≤_; omega)

theorem s32pruned (j e : ℕ) (small : 12+j<20) (enough : s32coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c8d0f2ac01a05a232) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd5242a80cee68137 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c5b23d83f11fc551e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdb917deb69229598 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c0ae0c2d301477ecd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c80f49eafcc8b29b1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cf2b300a221f77ef2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c98c3db2704b36d3a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7bfd4e86596eae0e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce36b3b0556071bbb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cec4ef0eb71b47c65) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c13d46e5f946c4bdb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c849725d8a108505a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c68e967159f1c535c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cde8fa63e7231cc23) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41efd8cf1c7f4509 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd6e26b16243b1bac) (by omega)

theorem s32tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s32coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6ced594553ecb3d9)) (p:=2) (edge c8d0f2ac01a05a232) {1} 3 ⟨s32labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c8d0f2ac01a05a232) {1} (by exact @c56c01b622d8b6879)
    (by omega) (by decide) (fun h => by exact @s32pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c5c34cfdaf5e4ba9c : Universal (edge c53394b964d705c3a) 19 :=
  combine_pieces c53394b964d705c3a c73e37a76cc883430 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0, .inr 1, .inr 2, .inl 11]).get
    19 3 (by exact @c144ef7b7ac46cd01) (by exact @c23283b870e88006f) (by decide) (by decide)

def cdc93677d73eba3a9 : Rule (edge c6ced594553ecb3d9) :=
  labelled_rule c6ced594553ecb3d9 c506505ea77394bb5 c53394b964d705c3a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c5c34cfdaf5e4ba9c) (by decide) (by decide)

theorem c83d17c3399851923 : Universal (edge c6ced594553ecb3d9) 29 :=
  ScoreSeed.by_scores ([c3de334e93044d2fb, ca6218baf391ae6db, cdc93677d73eba3a9] : List (Rule (edge c6ced594553ecb3d9))).get 29 12 16 (by decide) (PortOrder.turn_middle (D:=edge c6ced594553ecb3d9) (E:=edge ce5516440903cc9c8) (by decide) c08576f13f58c4d1a (by decide))

theorem s32r0t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 0 0) 29 :=
  SingleCatalog.placed _ c6ced594553ecb3d9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c83d17c3399851923) (by decide)

theorem c66e63780c0df06c1 : Universal (edge ced55502864951fb7) 14 :=
  LeafCertificates.relabel ced55502864951fb7 c51f0c95b5546d059 ([0, 1, 2, 4, 5, 6, 7, 8, 9, 3]).get false (by decide) (by decide) (by exact @c0c1613b7cf1de6b9) (by decide)

theorem c1678429bee208b00 : Universal (edge cf23d9c2acc7b87f6) 14 :=
  combine_pieces cf23d9c2acc7b87f6 ced55502864951fb7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0, .inr 1, .inr 2, .inl 8, .inl 9]).get
    14 3 (by exact @c66e63780c0df06c1) (by exact @c23283b870e88006f) (by decide) (by decide)

def c8f1a91cb9f4ac177 : Rule (edge c9cbafb5bf821c166) :=
  labelled_rule c9cbafb5bf821c166 c506505ea77394bb5 cf23d9c2acc7b87f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c1678429bee208b00) (by decide) (by decide)

theorem c0b12914ffed789ef : Universal (edge c9cbafb5bf821c166) 24 :=
  ScoreSeed.by_scores ([cab262b04ca1ab781, c8f1a91cb9f4ac177] : List (Rule (edge c9cbafb5bf821c166))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge c9cbafb5bf821c166) (E:=edge cba583fcc36ae7b20) (by decide) ce66a24a14112f782 (by decide))

def ce6bf4e8c800afcda : Rule (edge c5df0f22fb0e2f28e) :=
  labelled_rule c5df0f22fb0e2f28e c506505ea77394bb5 c9cbafb5bf821c166 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c0b12914ffed789ef) (by decide) (by decide)

theorem ca0f495efc5ba196e : Universal (edge c5df0f22fb0e2f28e) 26 :=
  ScoreSeed.by_scores ([c3ca6dcde727c76d5, c609704d12e285bb5, ce6bf4e8c800afcda] : List (Rule (edge c5df0f22fb0e2f28e))).get 26 11 15 (by decide) (PortOrder.turn_middle (D:=edge c5df0f22fb0e2f28e) (E:=edge c6c8115a40ef4c6bf) (by decide) cc820256704713dbe (by decide))

def ca292ec4a7719491d : Rule (edge c4bf5d5bfa0d13555) :=
  labelled_rule c4bf5d5bfa0d13555 c506505ea77394bb5 c5df0f22fb0e2f28e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @ca0f495efc5ba196e) (by decide) (by decide)

theorem c89db1f41526ba994 : Universal (edge c4bf5d5bfa0d13555) 28 :=
  ScoreSeed.by_scores ([ca9e583c7091e24bc, c1fde2befff71ecbe, ca292ec4a7719491d] : List (Rule (edge c4bf5d5bfa0d13555))).get 28 11 16 (by decide) (PortOrder.turn_middle (D:=edge c4bf5d5bfa0d13555) (E:=edge c235681b3696a225d) (by decide) c7ff90c63bf8e6a1b (by decide))

def ceb7d75a381cf0944 : Rule (edge cbcb1cb312388397e) :=
  labelled_rule cbcb1cb312388397e c506505ea77394bb5 c4bf5d5bfa0d13555 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c89db1f41526ba994) (by decide) (by decide)

theorem cb7f9e774ec9e9762 : Universal (edge cbcb1cb312388397e) 31 :=
  ScoreSeed.by_scores ([cd24a5c2fcb64b37b, c1cb68100dced707d, ceb7d75a381cf0944] : List (Rule (edge cbcb1cb312388397e))).get 31 13 17 (by decide) (PortOrder.turn_middle (D:=edge cbcb1cb312388397e) (E:=edge ce126315e3b7cfae8) (by decide) caaa67a971b77aaf2 (by decide))

theorem s32r1t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 1 0) 31 :=
  SingleCatalog.placed _ cbcb1cb312388397e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cb7f9e774ec9e9762) (by decide)

theorem cd5a8d70bda04c0c0 : Universal (edge cf0a9721e0af039f4) 19 :=
  combine_pieces cf0a9721e0af039f4 cdb988f8beddd5e25 ce7947ca6cbb01957 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 9, .inl 10]).get
    18 8 (by exact @c11a0fc987dbad11d) (by exact @c6e65cb480d534c6c) (by decide) (by decide)

def c13c6cace7c062d25 : Rule (edge c852246c4f8abd88a) :=
  labelled_rule c852246c4f8abd88a c4781a4657d72e7b6 cf0a9721e0af039f4 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @cd5a8d70bda04c0c0) (by decide) (by decide)

theorem c4073f6aa78d08907 : Universal (edge ce356dfca7fcf98f5) 28 :=
  LeafCertificates.relabel ce356dfca7fcf98f5 c4bf5d5bfa0d13555 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15]).get false (by decide) (by decide) (by exact @c89db1f41526ba994) (by decide)

def c9dfde4bab64e1ce6 : Rule (edge c454294c5ff8f34b0) :=
  labelled_rule c454294c5ff8f34b0 c506505ea77394bb5 ce356dfca7fcf98f5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c4073f6aa78d08907) (by decide) (by decide)

theorem c8d06fb69393129fd : Universal (edge c454294c5ff8f34b0) 30 :=
  ScoreSeed.by_scores ([c4c65e5acdea31710, c39c49f68ccde71ba, c9dfde4bab64e1ce6] : List (Rule (edge c454294c5ff8f34b0))).get 30 12 17 (by decide) (PortOrder.turn_middle (D:=edge c454294c5ff8f34b0) (E:=edge c088c7f80a570f5b9) (by decide) ce8482ce78cd95ced (by decide))

def cc999c42071a3e219 : Rule (edge c852246c4f8abd88a) :=
  labelled_rule c852246c4f8abd88a c506505ea77394bb5 c454294c5ff8f34b0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @c8d06fb69393129fd) (by decide) (by decide)

theorem ccdcb18494e9e5496 : Universal (edge c852246c4f8abd88a) 33 :=
  ScoreSeed.by_scores ([c2869f509394b535c, c13c6cace7c062d25, cc999c42071a3e219] : List (Rule (edge c852246c4f8abd88a))).get 33 14 18 (by decide) (PortOrder.turn_middle (D:=edge c852246c4f8abd88a) (E:=edge c441500452337ed42) (by decide) c42094452457a515d (by decide))

theorem s32r2t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 2 0) 33 :=
  SingleCatalog.placed _ c852246c4f8abd88a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ccdcb18494e9e5496) (by decide)

def cebf6b70c9a0eb25e : Rule (edge cb76a0407475f80c4) :=
  labelled_rule cb76a0407475f80c4 c506505ea77394bb5 c98762f9f600572f9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cf389838c08758c0e) (by decide) (by decide)

theorem c5435f28d0b35a055 : Universal (edge cb76a0407475f80c4) 35 :=
  ScoreSeed.by_scores ([c0b07b2370913088a, cdb4d185636e9359a, cebf6b70c9a0eb25e] : List (Rule (edge cb76a0407475f80c4))).get 35 15 19 (by decide) (PortOrder.turn_middle (D:=edge cb76a0407475f80c4) (E:=edge c77f3f7a2c7f7bd83) (by decide) cf8efaf04dd0fdff9 (by decide))

theorem s32r3t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 3 0) 35 :=
  SingleCatalog.placed _ cb76a0407475f80c4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c5435f28d0b35a055) (by decide)

theorem s32r4t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 4 0) 37 :=
  SingleCatalog.placed _ c1a519ca8edad9e3a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc006cf1318dfecaf) (by decide)

theorem c1fe9a5101b173ea9 : Universal (edge cd8c9484ad25a9a8e) 24 :=
  ScoreSeed.by_scores ([c93f2fa8c4cdbaf8a, c4486a7d39aae6df6] : List (Rule (edge cd8c9484ad25a9a8e))).get 24 11 14 (by decide) (PortOrder.turn_middle (D:=edge cd8c9484ad25a9a8e) (E:=edge c415f77c51dadb9c8) (by decide) c528ca5e4953b46c5 (by decide))

def ce9324e68920086a0 : Rule (edge cb79a20b2e6209850) :=
  labelled_rule cb79a20b2e6209850 c506505ea77394bb5 cd8c9484ad25a9a8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c1fe9a5101b173ea9) (by decide) (by decide)

theorem c4121dcf2f691a058 : Universal (edge cb79a20b2e6209850) 26 :=
  ScoreSeed.by_scores ([c166870d90ec4466f, c8a19fd7dff0232c4, ce9324e68920086a0] : List (Rule (edge cb79a20b2e6209850))).get 26 12 14 (by decide) c2d022f281a3909d6

def ca0a71f0980dc4b07 : Rule (edge c1457790f735bbfc8) :=
  labelled_rule c1457790f735bbfc8 c506505ea77394bb5 cb79a20b2e6209850 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c4121dcf2f691a058) (by decide) (by decide)

theorem cc174f763c96e0dfe : Universal (edge c1457790f735bbfc8) 28 :=
  ScoreSeed.by_scores ([c7f4de4317302acc8, c8f30ecf36c63517d, ca0a71f0980dc4b07] : List (Rule (edge c1457790f735bbfc8))).get 28 12 16 (by decide) (PortOrder.turn_middle (D:=edge c1457790f735bbfc8) (E:=edge cfe432bdc41034e2a) (by decide) c2a86ae10534ffab6 (by decide))

def c6f51668345bbb618 : Rule (edge c75ecb4130a7052f0) :=
  labelled_rule c75ecb4130a7052f0 c506505ea77394bb5 c1457790f735bbfc8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cc174f763c96e0dfe) (by decide) (by decide)

theorem c3bd3e06c598d55fb : Universal (edge c75ecb4130a7052f0) 31 :=
  ScoreSeed.by_scores ([c0004fd3b33c3413a, c22b2d057d2249918, c6f51668345bbb618] : List (Rule (edge c75ecb4130a7052f0))).get 31 13 17 (by decide) caa46bb4b51d3eae0

theorem s32r0t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 0 1) 31 :=
  SingleCatalog.placed _ c75ecb4130a7052f0 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c3bd3e06c598d55fb) (by decide)

def c45d5f00a2341920e : Rule (edge cade24f6746b50978) :=
  labelled_rule cade24f6746b50978 c4781a4657d72e7b6 c8624f7ec8a8fa2c0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inl 0, .inr (.inl 14), .inr (.inl 15)]).get
    1 19 (by exact @cd06fbaed28e3fe49) (by exact @c97f45650044e34e5) (by decide) (by decide)

theorem c468bd8beeb1f4585 : Universal (edge cc7f2f44c61a3f42f) 28 :=
  LeafCertificates.relabel cc7f2f44c61a3f42f c1457790f735bbfc8 ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4]).get false (by decide) (by decide) (by exact @cc174f763c96e0dfe) (by decide)

def c9a938e1036a390b9 : Rule (edge ce32184f634ed8f37) :=
  labelled_rule ce32184f634ed8f37 c506505ea77394bb5 cc7f2f44c61a3f42f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c468bd8beeb1f4585) (by decide) (by decide)

theorem c19c70641c423aaea : Universal (edge ce32184f634ed8f37) 29 :=
  ScoreSeed.by_scores ([c7115d24a0902cd2c, c1f1b163bc094e317, c9a938e1036a390b9] : List (Rule (edge ce32184f634ed8f37))).get 29 11 17 (by decide) (PortOrder.turn_middle (D:=edge ce32184f634ed8f37) (E:=edge cc857e220b6a86ae4) (by decide) c2b70f9fabfceb6ae (by decide))

def cd6083d28dacfae24 : Rule (edge cade24f6746b50978) :=
  labelled_rule cade24f6746b50978 c506505ea77394bb5 ce32184f634ed8f37 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @c19c70641c423aaea) (by decide) (by decide)

theorem c870b224e16d59f6c : Universal (edge cade24f6746b50978) 33 :=
  ScoreSeed.by_scores ([cd92a66a275c0f310, c45d5f00a2341920e, cd6083d28dacfae24] : List (Rule (edge cade24f6746b50978))).get 33 14 18 (by decide) ceaa120bf97d69350

theorem s32r1t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 1 1) 33 :=
  SingleCatalog.placed _ cade24f6746b50978 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c870b224e16d59f6c) (by decide)

def c2586e096823f4f3c : Rule (edge c46f56f645c7eaf74) :=
  labelled_rule c46f56f645c7eaf74 c506505ea77394bb5 c52093491b3c14d09 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cdb2b07c713d0af02) (by decide) (by decide)

theorem ca9a4d4b455b581c3 : Universal (edge c46f56f645c7eaf74) 35 :=
  ScoreSeed.by_scores ([cb2e1821a671b6783, cbf58f9fec0d6a42a, c2586e096823f4f3c] : List (Rule (edge c46f56f645c7eaf74))).get 35 15 19 (by decide) c43c90a93b316e25d

theorem s32r2t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 2 1) 35 :=
  SingleCatalog.placed _ c46f56f645c7eaf74 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca9a4d4b455b581c3) (by decide)

theorem c8a3db7f8d5a08726 : Universal (edge c26115490bd6a5743) 16 :=
  ScoreSeed.by_scores ([c0d6c5513bdbf8687, c63f4291f4ee91469, c92b5d4dd2e9f7be5, c5804e10d1273b9b9] : List (Rule (edge c26115490bd6a5743))).get 16 5 8 (by decide) (PortOrder.turn_middle (D:=edge c26115490bd6a5743) (E:=edge cf06e2ede79dd387c) (by decide) c1f4ac251b1d2692e (by decide))

def c274c8b1c85de9440 : Rule (edge ccdc95d1a65c6f410) :=
  labelled_rule ccdc95d1a65c6f410 c506505ea77394bb5 c26115490bd6a5743 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c8a3db7f8d5a08726) (by decide) (by decide)

theorem cb8f54dda45eb6822 : Universal (edge ccdc95d1a65c6f410) 18 :=
  ScoreSeed.by_scores ([c5ea22597e1d3eb09, c392607ab11faa0e6, c274c8b1c85de9440] : List (Rule (edge ccdc95d1a65c6f410))).get 18 6 9 (by decide) (PortOrder.turn_middle (D:=edge ccdc95d1a65c6f410) (E:=edge c66e66130728a9277) (by decide) c54deab83df322bd3 (by decide))

theorem cf6468905543c1081 : Universal (edge cd08f8beff2e0685e) 18 :=
  combine_pieces cd08f8beff2e0685e ccdc95d1a65c6f410 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inl 10, .inl 11, .inl 12]).get
    18 3 (by exact @cb8f54dda45eb6822) (by exact @c23283b870e88006f) (by decide) (by decide)

def c3cbbc646b70ce092 : Rule (edge cc18917a1ad2c5f17) :=
  labelled_rule cc18917a1ad2c5f17 c506505ea77394bb5 cd08f8beff2e0685e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cf6468905543c1081) (by decide) (by decide)

theorem c56e4e60d77d96288 : Universal (edge cc18917a1ad2c5f17) 30 :=
  ScoreSeed.by_scores ([c1a1d7a98cc73569e, c3cbbc646b70ce092] : List (Rule (edge cc18917a1ad2c5f17))).get 30 12 17 (by decide) c69840c975bf45d94

def c74f7c92644c57897 : Rule (edge c7e3a9d4a84ea019d) :=
  labelled_rule c7e3a9d4a84ea019d c506505ea77394bb5 cc18917a1ad2c5f17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 30 (by exact @c7227043c9b76d235) (by exact @c56e4e60d77d96288) (by decide) (by decide)

theorem c7dc2f9ba224205bf : Universal (edge c7e3a9d4a84ea019d) 33 :=
  PortOrder.by_crossing ([c5704c930d9f52eca, c74f7c92644c57897] : List (Rule (edge c7e3a9d4a84ea019d))).get ([cc01f19e096fbe2ac, c620678de8aa11125] : List (PortOrder.Rule (edge c7e3a9d4a84ea019d))).get 33 16 (by decide) (by decide) (by decide)

theorem s32r0t2 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true 0 2) 33 :=
  SingleCatalog.placed _ c7e3a9d4a84ea019d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c7dc2f9ba224205bf) (by decide)

theorem s32proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true r t)
    (29+2*r+2*t+s32cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6ced594553ecb3d9) 2 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s32cost r t)
  unfold s32cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s32r0t2 R ht
  exact s32tail r t _ (by omega) (by omega) R ht

noncomputable def s32 : SingleCatalog.Site :=
  ⟨"c16-028624654",c6ced594553ecb3d9,2,true,s32cost,0,s32cap,fun r t => by exact @s32proved r t⟩

theorem s33pruned (j e : ℕ) (small : 12+j<20) (enough : s33coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c8d0f2ac01a05a232) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd5242a80cee68137 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c5b23d83f11fc551e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd8c9484ad25a9a8e (Sum.elim (Option.elim · 2 ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1fe9a5101b173ea9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c80f49eafcc8b29b1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cf2b300a221f77ef2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c98c3db2704b36d3a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7bfd4e86596eae0e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce36b3b0556071bbb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cec4ef0eb71b47c65) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c13d46e5f946c4bdb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c849725d8a108505a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c68e967159f1c535c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cde8fa63e7231cc23) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41efd8cf1c7f4509 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd6e26b16243b1bac) (by omega)

theorem s33tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s33coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6ced594553ecb3d9)) (p:=6) (edge c8d0f2ac01a05a232) {1} 3 ⟨s33labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c8d0f2ac01a05a232) {1} (by exact @c56c01b622d8b6879)
    (by omega) (by decide) (fun h => by exact @s33pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s33r0t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 0 0) 29 :=
  SingleCatalog.placed _ ce356dfca7fcf98f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 14, 15, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c4073f6aa78d08907) (by decide)

theorem s33r1t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c454294c5ff8f34b0 (Sum.elim (Sum.elim ([0, 1, 5, 6, 7, 8, 2, 3, 4, 15, 9, 10, 11, 12, 13, 14]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c8d06fb69393129fd) (by decide)

theorem s33r2t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c852246c4f8abd88a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @ccdcb18494e9e5496) (by decide)

theorem s33r3t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 3 0) 35 :=
  SingleCatalog.placed _ cb76a0407475f80c4 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c5435f28d0b35a055) (by decide)

theorem s33r4t0 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 4 0) 37 :=
  SingleCatalog.placed _ c1a519ca8edad9e3a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cc006cf1318dfecaf) (by decide)

theorem s33r0t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 0 1) 31 :=
  SingleCatalog.placed _ ce32184f634ed8f37 (Sum.elim (Sum.elim ([0, 1, 5, 6, 7, 8, 2, 3, 4, 16, 9, 10, 11, 12, 13, 14]).get ([15]).get) ([]).get) false (by decide) (by decide) (by exact @c19c70641c423aaea) (by decide)

theorem s33r1t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 1 1) 33 :=
  SingleCatalog.placed _ cade24f6746b50978 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c870b224e16d59f6c) (by decide)

theorem s33r2t1 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 2 1) 35 :=
  SingleCatalog.placed _ c46f56f645c7eaf74 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @ca9a4d4b455b581c3) (by decide)

theorem s33r0t2 : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true 0 2) 33 :=
  SingleCatalog.placed _ c7e3a9d4a84ea019d (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c7dc2f9ba224205bf) (by decide)

theorem s33proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true r t)
    (29+2*r+2*t+s33cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6ced594553ecb3d9) 6 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s33cost r t)
  unfold s33cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s33r0t2 R ht
  exact s33tail r t _ (by omega) (by omega) R ht

noncomputable def s33 : SingleCatalog.Site :=
  ⟨"c16-028624654",c6ced594553ecb3d9,6,true,s33cost,0,s33cap,fun r t => by exact @s33proved r t⟩

def cdf397e41a02dca0e : Rule (edge c5e800b8e84af5214) :=
  labelled_rule c5e800b8e84af5214 c506505ea77394bb5 c0ad81d9c1db4ee67 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c228929d32efa8a9d) (by decide) (by decide)

theorem cba7ee0ede0bd89bb : Universal (edge c5e800b8e84af5214) 28 :=
  by_window ([cc0bfe4160dbba0f0, cdf397e41a02dca0e] : List (Rule (edge c5e800b8e84af5214))).get 28 0 13 (by decide) (by decide)

def c6cdbbd48ead39056 : Rule (edge cd17915fa16b03b6b) :=
  labelled_rule cd17915fa16b03b6b c506505ea77394bb5 c9f6db4a35015d4f2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c6e34943957d8a9e4) (by decide) (by decide)

theorem cee30c85e6ac86000 : Universal (edge cd17915fa16b03b6b) 30 :=
  by_window ([cf1224d561df11f79, c6cdbbd48ead39056] : List (Rule (edge cd17915fa16b03b6b))).get 30 0 13 (by decide) (by decide)

def c1d89b5ba83f601f9 : Rule (edge cf0e75d3b04a014ea) :=
  labelled_rule cf0e75d3b04a014ea c506505ea77394bb5 c919af38e645d2a3c ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf4eeb129fbf2f4c7) (by decide) (by decide)

theorem c8b1f5073993e5eaf : Universal (edge cf0e75d3b04a014ea) 32 :=
  by_window ([c1d89b5ba83f601f9, c27f1178be0d2a9e3] : List (Rule (edge cf0e75d3b04a014ea))).get 32 0 13 (by decide) (by decide)

def c696cf9c29fa1f47a : Rule (edge cf395a02542d3cc14) :=
  labelled_rule cf395a02542d3cc14 c506505ea77394bb5 c94053e71bc65aa63 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1256c47cb5a330bc) (by decide) (by decide)

theorem c5a9cad2b2b5036bb : Universal (edge cf395a02542d3cc14) 34 :=
  by_window ([c696cf9c29fa1f47a, c14bb468b84a61011] : List (Rule (edge cf395a02542d3cc14))).get 34 0 13 (by decide) (by decide)

def c53c8189c47bac54d : Rule (edge c40dbfe4119d8161c) :=
  labelled_rule c40dbfe4119d8161c c506505ea77394bb5 c8a04ca76872974b7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cc7cdffb603ce8399) (by decide) (by decide)

theorem c9d6726af81a03ea1 : Universal (edge c40dbfe4119d8161c) 36 :=
  by_window ([c53c8189c47bac54d, c3b01dc4d56b98f63] : List (Rule (edge c40dbfe4119d8161c))).get 36 0 13 (by decide) (by decide)

def c3897a293aee2860b : Rule (edge c29b658346de6f486) :=
  labelled_rule c29b658346de6f486 c506505ea77394bb5 c069f4838f2c4748b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1b47a34050e56295) (by decide) (by decide)

theorem cdb06b34339b8ad41 : Universal (edge c29b658346de6f486) 38 :=
  by_window ([c3897a293aee2860b, c938b9a2198c3624d] : List (Rule (edge c29b658346de6f486))).get 38 0 13 (by decide) (by decide)

theorem s85pruned (j e : ℕ) (small : 12+j<20) (enough : s85coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4bbd57626deef569) {7} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6963e48a245fb5f0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c2971c6f8a1688868) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c871bba69dfb8c2fc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c01bf9ee75ae9dd53) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5e800b8e84af5214 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cba7ee0ede0bd89bb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd17915fa16b03b6b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cee30c85e6ac86000) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf0e75d3b04a014ea (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c8b1f5073993e5eaf) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf395a02542d3cc14 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c5a9cad2b2b5036bb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c40dbfe4119d8161c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c9d6726af81a03ea1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c29b658346de6f486 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cdb06b34339b8ad41) (by omega)

theorem s85tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s85coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c517a599fdc8655bc)) (p:=12) (edge c4bbd57626deef569) {7} 3 ⟨s85labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c4bbd57626deef569) {7} (by exact @c29b432cee582281a)
    (by omega) (by decide) (fun h => by exact @s85pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({7} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c178916e62a0778a1 : Rule (edge c3ad8e16b749a1a22) :=
  labelled_rule c3ad8e16b749a1a22 c506505ea77394bb5 c20f072de787c2294 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c3007303c69599274) (by decide) (by decide)

theorem c47c7b378943be552 : Universal (edge c3ad8e16b749a1a22) 19 :=
  by_window ([cba6b2eb979d1c7ef, c73b056a85f5813db, caf48ba89fd9725de, c178916e62a0778a1] : List (Rule (edge c3ad8e16b749a1a22))).get 19 0 9 (by decide) (by decide)

def c2f463731e0fff58a : Rule (edge c13a3698f31706f71) :=
  labelled_rule c13a3698f31706f71 c506505ea77394bb5 c3ad8e16b749a1a22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c47c7b378943be552) (by decide) (by decide)

theorem c430e48e03b415c41 : Universal (edge c13a3698f31706f71) 21 :=
  by_window ([c303db74aa71a4170, cca79549d78900bd6, c2f463731e0fff58a, c6c1fc06a1c5df8a7] : List (Rule (edge c13a3698f31706f71))).get 21 0 10 (by decide) (by decide)

def c8834eb52a471614e : Rule (edge c5c1af4b28eb2ff17) :=
  labelled_rule c5c1af4b28eb2ff17 c506505ea77394bb5 c13a3698f31706f71 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c430e48e03b415c41) (by decide) (by decide)

theorem c93efacbd5e6ed0d9 : Universal (edge c5c1af4b28eb2ff17) 24 :=
  by_window ([c96aefb4f4e5a2570, c0b63a6de597d563e, c8834eb52a471614e] : List (Rule (edge c5c1af4b28eb2ff17))).get 24 0 12 (by decide) (by decide)

def c0a142aabb60a89f0 : Rule (edge c517a599fdc8655bc) :=
  labelled_rule c517a599fdc8655bc c506505ea77394bb5 c5c1af4b28eb2ff17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c93efacbd5e6ed0d9) (by decide) (by decide)

theorem c0d02e06022110337 : Universal (edge c517a599fdc8655bc) 29 :=
  by_window ([c6c05f67e9ef108fe, c0a142aabb60a89f0, c0cb3185aa0651f9a] : List (Rule (edge c517a599fdc8655bc))).get 29 0 13 (by decide) (by decide)

theorem s85r0t0 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c517a599fdc8655bc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0d02e06022110337) (by decide)

def c7ab72ae29c2705a3 : Rule (edge c2dad10acde00b17a) :=
  labelled_rule c2dad10acde00b17a c4038fb9b25c265fd c799d0a2e5ef17f6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @cfc3a46b0d0626b37) (by decide) (by decide)

def c911994c8f764d37a : Rule (edge ccbda3c574545fe03) :=
  labelled_rule ccbda3c574545fe03 c333a878e83ea8d96 c799d0a2e5ef17f6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @cfc3a46b0d0626b37) (by decide) (by decide)

def ce66c9d672b0def41 : Rule (edge c1634fa3d558165f3) :=
  labelled_rule c1634fa3d558165f3 c318e866e782d32cc c799d0a2e5ef17f6b ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @cfc3a46b0d0626b37) (by decide) (by decide)

theorem c31da075e4502cc99 : Universal (edge c1634fa3d558165f3) 24 :=
  by_window ([cdc55f538e0160729, cdfdfd69c4f9d3ab1, ce66c9d672b0def41] : List (Rule (edge c1634fa3d558165f3))).get 24 2 10 (by decide) (by decide)

def cb891828926876812 : Rule (edge ccbda3c574545fe03) :=
  labelled_rule ccbda3c574545fe03 c506505ea77394bb5 c1634fa3d558165f3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c31da075e4502cc99) (by decide) (by decide)

theorem c5c77b3d8287701b2 : Universal (edge ccbda3c574545fe03) 27 :=
  by_window ([c48bf04ffbd3fb97f, c911994c8f764d37a, cb891828926876812] : List (Rule (edge ccbda3c574545fe03))).get 27 0 12 (by decide) (by decide)

def cadc2f4d4b3391039 : Rule (edge c2dad10acde00b17a) :=
  labelled_rule c2dad10acde00b17a c506505ea77394bb5 ccbda3c574545fe03 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c5c77b3d8287701b2) (by decide) (by decide)

theorem cc0cb813a69bde680 : Universal (edge c2dad10acde00b17a) 31 :=
  by_window ([cc80f554618cc6eae, c7ab72ae29c2705a3, cadc2f4d4b3391039] : List (Rule (edge c2dad10acde00b17a))).get 31 0 13 (by decide) (by decide)

theorem s85r1t0 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c2dad10acde00b17a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc0cb813a69bde680) (by decide)

theorem s85r2t0 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c938b42613d0b3e3c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cc92ba435d5d02fea) (by decide)

theorem c1c56cb6f12dcb0e7 : Universal (edge c4a5ee263803eaa85) 35 :=
  by_window ([cf707db57bccdc0be, cea64f174b7e98d25] : List (Rule (edge c4a5ee263803eaa85))).get 35 12 0 (by decide) (by decide)

theorem s85r3t0 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c4a5ee263803eaa85 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c1c56cb6f12dcb0e7) (by decide)

theorem c824937e9f7bb55c7 : Universal (edge ca2750a4a0e9cfe88) 22 :=
  combine_pieces ca2750a4a0e9cfe88 c83ac70284df2525c c27f045482b4c24b2 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 9 (by exact @c4ca831ab76e77f37) (by exact @c76806c73759d4979) (by decide) (by decide)

def c0cb14163a56e7a4e : Rule (edge c97ce8be2ae4814f6) :=
  labelled_rule c97ce8be2ae4814f6 ca2750a4a0e9cfe88 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c824937e9f7bb55c7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ce72ce5f2e972e245 : Universal (edge c97ce8be2ae4814f6) 37 :=
  by_window ([c0cb14163a56e7a4e, c19b62bdf9b480872] : List (Rule (edge c97ce8be2ae4814f6))).get 37 14 0 (by decide) (by decide)

theorem s85r4t0 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c97ce8be2ae4814f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ce72ce5f2e972e245) (by decide)

def c0a0455c22c8c7124 : Rule (edge c9429696ed410b160) :=
  labelled_rule c9429696ed410b160 c333a878e83ea8d96 ca393f28653f9e2e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c819a769b53f1f0ce) (by decide) (by decide)

theorem c5b35a5646f70e8c9 : Universal (edge c9429696ed410b160) 31 :=
  by_window ([c7b1d3d0276b65fa5, c0a0455c22c8c7124] : List (Rule (edge c9429696ed410b160))).get 31 3 13 (by decide) (by decide)

theorem s85r0t1 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c9429696ed410b160 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5b35a5646f70e8c9) (by decide)

def c46bda699e2e3fa9d : Rule (edge cff8ca4afecac4125) :=
  labelled_rule cff8ca4afecac4125 c4038fb9b25c265fd ca393f28653f9e2e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @c819a769b53f1f0ce) (by decide) (by decide)

theorem cd7922151f7f7b6c2 : Universal (edge cff8ca4afecac4125) 33 :=
  by_window ([c1404f5754a788774, c46bda699e2e3fa9d] : List (Rule (edge cff8ca4afecac4125))).get 33 4 13 (by decide) (by decide)

theorem s85r1t1 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cff8ca4afecac4125 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cd7922151f7f7b6c2) (by decide)

def ce2ff5e4d47fef8dd : Rule (edge c9b88f5161830d043) :=
  labelled_rule c9b88f5161830d043 c23c160a343dda29e ca393f28653f9e2e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c819a769b53f1f0ce) (by decide) (by decide)

theorem c9b36b37888c856a6 : Universal (edge c9b88f5161830d043) 35 :=
  by_window ([cafbf5742d642872d, ce2ff5e4d47fef8dd] : List (Rule (edge c9b88f5161830d043))).get 35 5 13 (by decide) (by decide)

theorem s85r2t1 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c9b88f5161830d043 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c9b36b37888c856a6) (by decide)

def cfe2cec11013a3657 : Rule (edge cc0eb7aad69b02f89) :=
  labelled_rule cc0eb7aad69b02f89 c333a878e83ea8d96 c0ad81d9c1db4ee67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c228929d32efa8a9d) (by decide) (by decide)

theorem c54327ded51681066 : Universal (edge cc0eb7aad69b02f89) 33 :=
  by_window ([c5ba7e1e76cf80d0c, cfe2cec11013a3657] : List (Rule (edge cc0eb7aad69b02f89))).get 33 3 13 (by decide) (by decide)

theorem s85r0t2 : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true 0 2) 33 :=
  SingleCatalog.placed _ cc0eb7aad69b02f89 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c54327ded51681066) (by decide)

theorem s85proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true r t)
    (29+2*r+2*t+s85cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c517a599fdc8655bc) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s85cost r t)
  unfold s85cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s85r0t2 R ht
  exact s85tail r t _ (by omega) (by omega) R ht

noncomputable def s85 : SingleCatalog.Site :=
  ⟨"c16-224298458",c517a599fdc8655bc,12,true,s85cost,0,s85cap,fun r t => by exact @s85proved r t⟩

theorem s115tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s115coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c1544a59d58b56272)) (p:=12) (edge c580575306a20aebe) {0} 3 ⟨s115labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c580575306a20aebe) {0} (by exact @c41b1573782f1c594)
    (by omega) (by decide) (fun h => by exact @s115pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s115r5t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c292016168a2c29c8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c708c8a84266abc1d) (by decide)

noncomputable def cb379329c57ce9457 : PortOrder.Rule (edge c99ef2d253f6d16cd) :=
  PortOrder.labelled c99ef2d253f6d16cd (PortOrder.four 0 3 17 0) (PortOrder.four 0 3 18 0) (PortOrder.four 0 20 18 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb89538c58e2da476 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 cb89538c58e2da476 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cf32927e80fc57363) (by exact @c7227043c9b76d235))
    c493e2c340f116be8 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c99ef2d253f6d16cd.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 cb89538c58e2da476 c506505ea77394bb5) p)) (c493e2c340f116be8 e.1) (c493e2c340f116be8 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem ceddc2a39eb670dcc : Universal (edge c99ef2d253f6d16cd) 41 :=
  PortOrder.by_crossing ([] : List (Rule (edge c99ef2d253f6d16cd))).get ([cb379329c57ce9457, ca0e17da5a2c06a5e] : List (PortOrder.Rule (edge c99ef2d253f6d16cd))).get 41 20 (by decide) (by decide) (by decide)

theorem s115r6t0 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 6 0) 41 :=
  SingleCatalog.placed _ c99ef2d253f6d16cd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ceddc2a39eb670dcc) (by decide)

theorem c5fcdc9da814225bf : Universal (edge c62bae15cadbba54e) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c62bae15cadbba54e))).get ([c12b246dbf42c32ff, cca970f3604bb39ca] : List (PortOrder.Rule (edge c62bae15cadbba54e))).get 39 19 (by decide) (by decide) (by decide)

theorem s115r4t1 : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c62bae15cadbba54e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5fcdc9da814225bf) (by decide)

theorem s115proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c1544a59d58b56272) 12 true r t)
    (29+2*r+2*t+s115cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c1544a59d58b56272) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s115cost r t)
  unfold s115cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s115r0t3 R ht
  exact s115tail r t _ (by omega) (by omega) R ht

noncomputable def s115 : SingleCatalog.Site :=
  ⟨"c16-328613576",c1544a59d58b56272,12,true,s115cost,0,s115cap,fun r t => by exact @s115proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

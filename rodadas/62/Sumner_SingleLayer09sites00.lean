import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x10
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x05
import Sumner_SingleLayer04x03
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

theorem s56tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s56coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cdeecfdf696e40ff3)) (p:=12) (edge c47ae0e481ce0ee65) {0} 3 ⟨s56labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c47ae0e481ce0ee65) {0} (by exact @c67ca813caba3f1ed)
    (by omega) (by decide) (fun h => by exact @s56pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c1cf59539b7c09d9f : Universal (edge c6c93a651213bc4fc) 20 :=
  combine_pieces c6c93a651213bc4fc cb9c76107cb1cc822 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 4 (by exact @c244a831b4e9e6f96) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb3422d8683dfbf72 : Rule (edge cdeecfdf696e40ff3) :=
  labelled_rule cdeecfdf696e40ff3 c506505ea77394bb5 c6c93a651213bc4fc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1cf59539b7c09d9f) (by decide) (by decide)

theorem c6c8b104a31922a1e : Universal (edge cdeecfdf696e40ff3) 29 :=
  ScoreSeed.by_scores ([c08609bff915a0e4b, cb3422d8683dfbf72] : List (Rule (edge cdeecfdf696e40ff3))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge cdeecfdf696e40ff3) (E:=edge ca989cace031e6a43) (by decide) c3dea875bfe87b917 (by decide))

theorem s56r0t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cdeecfdf696e40ff3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c6c8b104a31922a1e) (by decide)

theorem c6746b35c181120ed : Universal (edge c7a892eefa6e489f6) 14 :=
  LeafCertificates.relabel c7a892eefa6e489f6 cef709fd2d8ef232f ([1, 3, 4, 5, 6, 2, 0, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @c7d4632bf9b964768) (by decide)

def c3fed8944d8c7fc10 : Rule (edge c2dd873e3dbd17a57) :=
  labelled_rule c2dd873e3dbd17a57 c506505ea77394bb5 c7a892eefa6e489f6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c6746b35c181120ed) (by decide) (by decide)

theorem c3b24fb284844f060 : Universal (edge c2dd873e3dbd17a57) 22 :=
  by_window ([c3fed8944d8c7fc10, c655e7a01dfdd96b5] : List (Rule (edge c2dd873e3dbd17a57))).get 22 0 11 (by decide) (by decide)

theorem c6f2e0063f54d45f0 : Universal (edge c03a0abcea97b8326) 22 :=
  combine_pieces c03a0abcea97b8326 c2dd873e3dbd17a57 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 4 (by exact @c3b24fb284844f060) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cc0df57a2689fdda4 : Rule (edge cdabdce6ea0ac655a) :=
  labelled_rule cdabdce6ea0ac655a c506505ea77394bb5 c03a0abcea97b8326 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c6f2e0063f54d45f0) (by decide) (by decide)

theorem cd473e032bd541c69 : Universal (edge cdabdce6ea0ac655a) 31 :=
  ScoreSeed.by_scores ([c5872375ce4d0b564, cc0df57a2689fdda4] : List (Rule (edge cdabdce6ea0ac655a))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge cdabdce6ea0ac655a) (E:=edge cf58c87a7668a8066) (by decide) c9d7d458a2c6e698f (by decide))

theorem s56r1t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cdabdce6ea0ac655a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cd473e032bd541c69) (by decide)

theorem c3753d5476bb9d498 : Universal (edge cb279ebee23afacd8) 22 :=
  combine_pieces cb279ebee23afacd8 c9b6be4249e867711 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    22 4 (by exact @ccec498d4f8c1deee) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c6260390b2d8dab8c : Rule (edge c9c3185f2b7dd8916) :=
  labelled_rule c9c3185f2b7dd8916 c506505ea77394bb5 cb279ebee23afacd8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c3753d5476bb9d498) (by decide) (by decide)

theorem c870417f17ed2f3c7 : Universal (edge c9c3185f2b7dd8916) 33 :=
  ScoreSeed.by_scores ([cc89857dc324dc46e, c6260390b2d8dab8c] : List (Rule (edge c9c3185f2b7dd8916))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c9c3185f2b7dd8916) (E:=edge cea7008813f36cad1) (by decide) c73fd0b458852a020 (by decide))

theorem s56r2t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c9c3185f2b7dd8916 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c870417f17ed2f3c7) (by decide)

theorem c0ccbf7c1892ac46d : Universal (edge cc049fe2f0eabb6d4) 23 :=
  by_window ([c71d58e94fcb9037e, cdbf1cd2dd749e01c, cada30b5192a774ea] : List (Rule (edge cc049fe2f0eabb6d4))).get 23 0 11 (by decide) (by decide)

theorem cf134ab8e2c1bd172 : Universal (edge c3d326c8e5d2f6d5e) 23 :=
  combine_pieces c3d326c8e5d2f6d5e cc049fe2f0eabb6d4 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 4 (by exact @c0ccbf7c1892ac46d) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c7c0d8ff90fdee555 : Rule (edge cef0a136dec4a69e5) :=
  labelled_rule cef0a136dec4a69e5 c506505ea77394bb5 c3d326c8e5d2f6d5e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cf134ab8e2c1bd172) (by decide) (by decide)

theorem c726cdbb4d09d5d3c : Universal (edge cef0a136dec4a69e5) 35 :=
  ScoreSeed.by_scores ([cbd585d8924dea44a, c7c0d8ff90fdee555, c7f2526549742ea18] : List (Rule (edge cef0a136dec4a69e5))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge cef0a136dec4a69e5) (E:=edge cc8fa664327d0a9d7) (by decide) c3bc3b552b66aeb97 (by decide))

theorem s56r3t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cef0a136dec4a69e5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c726cdbb4d09d5d3c) (by decide)

def c072c0718f0792e2b : Rule (edge c52e347ee5ed89c79) :=
  labelled_rule c52e347ee5ed89c79 c506505ea77394bb5 cd85bc3ad726a1f02 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c67c97953558f96aa) (by decide) (by decide)

theorem c89882e39bd1af7c6 : Universal (edge c52e347ee5ed89c79) 25 :=
  by_window ([c2c4742c713c3f348, c072c0718f0792e2b, c70ec8d043c88b75b] : List (Rule (edge c52e347ee5ed89c79))).get 25 0 11 (by decide) (by decide)

theorem c1e5f91e7e880bbf6 : Universal (edge cf10c56b6dd83ca8b) 25 :=
  combine_pieces cf10c56b6dd83ca8b c52e347ee5ed89c79 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c89882e39bd1af7c6) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c72fbdb2086a83a1c : Rule (edge c50f64decd16b9c48) :=
  labelled_rule c50f64decd16b9c48 c506505ea77394bb5 cf10c56b6dd83ca8b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c1e5f91e7e880bbf6) (by decide) (by decide)

theorem c53def5e405fee77e : Universal (edge c50f64decd16b9c48) 37 :=
  ScoreSeed.by_scores ([cf5d341efdceac593, c72fbdb2086a83a1c, c0e397bb3c4a2fcd1] : List (Rule (edge c50f64decd16b9c48))).get 37 17 21 (by decide) (PortOrder.turn_middle (D:=edge c50f64decd16b9c48) (E:=edge c0c223e5c9f384fb4) (by decide) c79e80e10b5294864 (by decide))

theorem s56r4t0 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c50f64decd16b9c48 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c53def5e405fee77e) (by decide)

theorem ccb783ef1480d6816 : Universal (edge c24ef1c80f8352013) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c24ef1c80f8352013))).get ([ca89f910fc37ba913, cf0c18ace81cd150f, ccca5d925e0ad73d5] : List (PortOrder.Rule (edge c24ef1c80f8352013))).get 39 19 (by decide) (by decide) (by decide)

theorem s56r4t1 : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c24ef1c80f8352013 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ccb783ef1480d6816) (by decide)

theorem s56proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true r t)
    (29+2*r+2*t+s56cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cdeecfdf696e40ff3) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s56cost r t)
  unfold s56cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s56r0t3 R ht
  exact s56tail r t _ (by omega) (by omega) R ht

noncomputable def s56 : SingleCatalog.Site :=
  ⟨"c16-133620818",cdeecfdf696e40ff3,12,true,s56cost,1,s56cap,fun r t => by exact @s56proved r t⟩

theorem c27f160de777ecac8 : Universal (edge c5f980b2a79ddcff0) 22 :=
  by_window ([c5c3b61bc4e45ee89, c5de760347146ec2d] : List (Rule (edge c5f980b2a79ddcff0))).get 22 0 11 (by decide) (by decide)

theorem s58tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s58coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9c8008e588f0271f)) (p:=12) (edge c5f980b2a79ddcff0) {0} 3 ⟨s58labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c5f980b2a79ddcff0) {0} (by exact @c27f160de777ecac8)
    (by omega) (by decide) (fun h => by exact @s58pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c945dd72e6360791e : Universal (edge c59d2306a7aac9b25) 22 :=
  ScoreSeed.by_scores ([c1f36e2043164d859, c819b5c2e3008af8a, c472771c5f1f6b0d4] : List (Rule (edge c59d2306a7aac9b25))).get 22 10 13 (by decide) (PortOrder.turn_middle (D:=edge c59d2306a7aac9b25) (E:=edge c62a98f7b88d98c39) (by decide) c9ffcfe4e814bbfd6 (by decide))

theorem c7b225080d9a848ce : Universal (edge c7e6270d34d997c18) 22 :=
  combine_pieces c7e6270d34d997c18 c59d2306a7aac9b25 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @c945dd72e6360791e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c8d7e14ea843c4183 : Rule (edge c9c8008e588f0271f) :=
  labelled_rule c9c8008e588f0271f c506505ea77394bb5 c7e6270d34d997c18 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7b225080d9a848ce) (by decide) (by decide)

def c0f1f60317e29073c : Rule (edge c9c8008e588f0271f) :=
  labelled_rule c9c8008e588f0271f c6908af8c87dfe9b6 cb9c76107cb1cc822 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c244a831b4e9e6f96) (by decide) (by decide)

theorem ca2bd9555625621d4 : Universal (edge c9c8008e588f0271f) 29 :=
  ScoreSeed.by_scores ([c6dd0e885cb399d25, c8d7e14ea843c4183, c0f1f60317e29073c] : List (Rule (edge c9c8008e588f0271f))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c9c8008e588f0271f) (E:=edge c08080486a183fdcb) (by decide) cc79caa3f2554a7da (by decide))

theorem s58r0t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c9c8008e588f0271f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ca2bd9555625621d4) (by decide)

theorem c80e28e7aba3f571b : Universal (edge cb4783e5b954299e2) 24 :=
  ScoreSeed.by_scores ([cbb203b583c10d2aa, cdb5d75d320ed5178] : List (Rule (edge cb4783e5b954299e2))).get 24 11 15 (by decide) (PortOrder.turn_middle (D:=edge cb4783e5b954299e2) (E:=edge ca05be52444c51056) (by decide) c858fa1028e33e63d (by decide))

theorem ca6182113f86c0cbb : Universal (edge ce2f674f05eb0842d) 24 :=
  combine_pieces ce2f674f05eb0842d cb4783e5b954299e2 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c80e28e7aba3f571b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c8095485c855816dd : Rule (edge c270780d021801b4c) :=
  labelled_rule c270780d021801b4c c506505ea77394bb5 ce2f674f05eb0842d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ca6182113f86c0cbb) (by decide) (by decide)

def cb1c3aff827360401 : Rule (edge c270780d021801b4c) :=
  labelled_rule c270780d021801b4c c6908af8c87dfe9b6 c2dd873e3dbd17a57 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c3b24fb284844f060) (by decide) (by decide)

theorem c1645e058346330e1 : Universal (edge c270780d021801b4c) 31 :=
  ScoreSeed.by_scores ([cc3d0f5ce2f5df18f, c8095485c855816dd, cb1c3aff827360401] : List (Rule (edge c270780d021801b4c))).get 31 14 21 (by decide) (PortOrder.turn_middle (D:=edge c270780d021801b4c) (E:=edge cb16d1fec6b431020) (by decide) c55c0b4213f85a741 (by decide))

theorem s58r1t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c270780d021801b4c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c1645e058346330e1) (by decide)

def c3e2a99b48f8bc54c : Rule (edge c26fc6609f920e14c) :=
  labelled_rule c26fc6609f920e14c c6908af8c87dfe9b6 c9b6be4249e867711 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @ccec498d4f8c1deee) (by decide) (by decide)

theorem cbb13e00cf4c894b3 : Universal (edge c5131b1359fde1ede) 18 :=
  combine_pieces c5131b1359fde1ede c1f1934c017ea34be cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @ca5aaad5fef0cad89) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def ce9ff9e21128c0de2 : Rule (edge cf34d7725e5886f19) :=
  labelled_rule cf34d7725e5886f19 c506505ea77394bb5 c5131b1359fde1ede ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cbb13e00cf4c894b3) (by decide) (by decide)

theorem c252cbf7f6ea5d9bb : Universal (edge cf34d7725e5886f19) 26 :=
  ScoreSeed.by_scores ([c9f69b0d9e80e35e3, ce9ff9e21128c0de2, c3f19f8ebe18c8b11] : List (Rule (edge cf34d7725e5886f19))).get 26 12 15 (by decide) (PortOrder.turn_middle (D:=edge cf34d7725e5886f19) (E:=edge c2337d8ea67d34677) (by decide) c50e3aa7fc4b16197 (by decide))

theorem c6fb93ce7f95b0936 : Universal (edge c8eac77f314af17be) 26 :=
  combine_pieces c8eac77f314af17be cf34d7725e5886f19 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @c252cbf7f6ea5d9bb) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc5b3355637b0e08c : Rule (edge c26fc6609f920e14c) :=
  labelled_rule c26fc6609f920e14c c506505ea77394bb5 c8eac77f314af17be ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c6fb93ce7f95b0936) (by decide) (by decide)

theorem c9c88782ffa76c946 : Universal (edge c26fc6609f920e14c) 33 :=
  ScoreSeed.by_scores ([c4321f5fb6943a43c, c3e2a99b48f8bc54c, cc5b3355637b0e08c] : List (Rule (edge c26fc6609f920e14c))).get 33 15 21 (by decide) (PortOrder.turn_middle (D:=edge c26fc6609f920e14c) (E:=edge c98f35a80d9f9560d) (by decide) ca17f199e597f65dd (by decide))

theorem s58r2t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c26fc6609f920e14c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c9c88782ffa76c946) (by decide)

def cf133f18864e3837a : Rule (edge cea88879ad23093c2) :=
  labelled_rule cea88879ad23093c2 c6908af8c87dfe9b6 cc049fe2f0eabb6d4 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 23 (by exact @cad6b16d14ebaaee9) (by exact @c0ccbf7c1892ac46d) (by decide) (by decide)

theorem cc1264262ba7d54b4 : Universal (edge ccb98cf5b483ad9b9) 28 :=
  combine_pieces ccb98cf5b483ad9b9 c63549862b04a84e7 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @c31abf7a7a6bfd952) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c87b203e5f75bf882 : Rule (edge cea88879ad23093c2) :=
  labelled_rule cea88879ad23093c2 c506505ea77394bb5 ccb98cf5b483ad9b9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cc1264262ba7d54b4) (by decide) (by decide)

def ce8701a77ffd2a22f : Rule (edge cea88879ad23093c2) :=
  labelled_rule cea88879ad23093c2 c610b7f39ce6e06a1 c5f980b2a79ddcff0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 22 (by exact @c3ce7e2d578d5b7e1) (by exact @c27f160de777ecac8) (by decide) (by decide)

theorem c702fefa1ef30aa24 : Universal (edge cea88879ad23093c2) 35 :=
  ScoreSeed.by_scores ([c17087bdab38ec74c, cf133f18864e3837a, c87b203e5f75bf882, ce8701a77ffd2a22f] : List (Rule (edge cea88879ad23093c2))).get 35 16 21 (by decide) (PortOrder.turn_middle (D:=edge cea88879ad23093c2) (E:=edge c30707927381278c0) (by decide) c336655a57e70a5f6 (by decide))

theorem s58r3t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cea88879ad23093c2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c702fefa1ef30aa24) (by decide)

theorem cc2303436e850da76 : Universal (edge cf51f025251fadd03) 23 :=
  ScoreSeed.by_scores ([c91a87dd437727de7, c13c0795ca2e49c15, c5aed9ba3dca87752] : List (Rule (edge cf51f025251fadd03))).get 23 10 13 (by decide) (PortOrder.turn_middle (D:=edge cf51f025251fadd03) (E:=edge cbd119c7543c6bb01) (by decide) c5525e0be86c56861 (by decide))

theorem c28e26100c74e0ed1 : Universal (edge c6311e7cc58a2b814) 23 :=
  combine_pieces c6311e7cc58a2b814 cf51f025251fadd03 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 2 (by exact @cc2303436e850da76) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5626a6cf0c4afcb0 : Rule (edge c1b6daf31778a29db) :=
  labelled_rule c1b6daf31778a29db c506505ea77394bb5 c6311e7cc58a2b814 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c28e26100c74e0ed1) (by decide) (by decide)

theorem cffed90abafddf8af : Universal (edge c7e9e9dd0d287ec27) 21 :=
  ScoreSeed.by_scores ([ca5c72be2e16b2659, cb3b932ee236680c1, ce4c1d4f9acb326ff] : List (Rule (edge c7e9e9dd0d287ec27))).get 21 8 10 (by decide) c93f946a66fb60b1c

def c2f392e5e480d7f21 : Rule (edge c1b6daf31778a29db) :=
  labelled_rule c1b6daf31778a29db c6908af8c87dfe9b6 c7e9e9dd0d287ec27 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 21 (by exact @cad6b16d14ebaaee9) (by exact @cffed90abafddf8af) (by decide) (by decide)

theorem c47844371de1b950e : Universal (edge c1b6daf31778a29db) 31 :=
  ScoreSeed.by_scores ([c050f497c0e886e3d, c5626a6cf0c4afcb0, c2f392e5e480d7f21] : List (Rule (edge c1b6daf31778a29db))).get 31 14 20 (by decide) cb6feff9ef812932e

theorem s58r0t1 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c1b6daf31778a29db (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c47844371de1b950e) (by decide)

theorem cdcfb18cc5702e3c9 : Universal (edge c095b3da1ddd2ed90) 24 :=
  ScoreSeed.by_scores ([c09112ce898c85e86, ca261cc022c961767, c0191e92bfec57e3a] : List (Rule (edge c095b3da1ddd2ed90))).get 24 10 15 (by decide) (PortOrder.turn_middle (D:=edge c095b3da1ddd2ed90) (E:=edge c7eb04a33d5b23eab) (by decide) c2b6ec607fdd59a61 (by decide))

theorem cedf53a455ee86560 : Universal (edge c34af499cde5e6d80) 24 :=
  combine_pieces c34af499cde5e6d80 c095b3da1ddd2ed90 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @cdcfb18cc5702e3c9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c37ef7ac716e09174 : Rule (edge c871c9fca79897ed9) :=
  labelled_rule c871c9fca79897ed9 c506505ea77394bb5 c34af499cde5e6d80 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cedf53a455ee86560) (by decide) (by decide)

theorem c6fab662ebfcfc352 : Universal (edge c35321d3db38d619a) 22 :=
  by_window ([c6f3beb1dd31a7536, c52b7a57f4b376661] : List (Rule (edge c35321d3db38d619a))).get 22 0 11 (by decide) (by decide)

def cb55eec9a0addb6d4 : Rule (edge c871c9fca79897ed9) :=
  labelled_rule c871c9fca79897ed9 c6908af8c87dfe9b6 c35321d3db38d619a ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c6fab662ebfcfc352) (by decide) (by decide)

theorem cc943853926bcf608 : Universal (edge c871c9fca79897ed9) 33 :=
  ScoreSeed.by_scores ([c79d12b94fb4ccdf3, c37ef7ac716e09174, cb55eec9a0addb6d4] : List (Rule (edge c871c9fca79897ed9))).get 33 15 21 (by decide) ce237028d54ee312f

theorem s58r1t1 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c871c9fca79897ed9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc943853926bcf608) (by decide)

def cbe70d6cea02db593 : Rule (edge c1da82d3c792a8727) :=
  labelled_rule c1da82d3c792a8727 c506505ea77394bb5 c329989b43e61ca39 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5440f6e5f77f8c07) (by decide) (by decide)

theorem c44fa9291ce37e104 : Universal (edge c1da82d3c792a8727) 22 :=
  by_window ([c270c9970c8206679, cbe70d6cea02db593, c64a411f0eb5654a9] : List (Rule (edge c1da82d3c792a8727))).get 22 0 11 (by decide) (by decide)

def ca8042dbc954adfba : Rule (edge c8f2c62a25e79ddc4) :=
  labelled_rule c8f2c62a25e79ddc4 c6908af8c87dfe9b6 c1da82d3c792a8727 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c44fa9291ce37e104) (by decide) (by decide)

theorem c01360b4cffdb39b3 : Universal (edge cc46ee775aa8b1e39) 26 :=
  ScoreSeed.by_scores ([c36e1dbab7495ff8d, c83187c7771b3fff5, c437f10579595ed68] : List (Rule (edge cc46ee775aa8b1e39))).get 26 11 15 (by decide) (PortOrder.turn_middle (D:=edge cc46ee775aa8b1e39) (E:=edge c73a185111ba86cf8) (by decide) c98606a119477ae10 (by decide))

theorem c90d1445ec0068511 : Universal (edge ce199c27cc1f9bb94) 26 :=
  combine_pieces ce199c27cc1f9bb94 cc46ee775aa8b1e39 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @c01360b4cffdb39b3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c74c2eeb7939f31c4 : Rule (edge c8f2c62a25e79ddc4) :=
  labelled_rule c8f2c62a25e79ddc4 c506505ea77394bb5 ce199c27cc1f9bb94 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c90d1445ec0068511) (by decide) (by decide)

theorem cb1e785cf6f9b5273 : Universal (edge c8f2c62a25e79ddc4) 35 :=
  ScoreSeed.by_scores ([c64ce028aac840df8, ca8042dbc954adfba, c74c2eeb7939f31c4] : List (Rule (edge c8f2c62a25e79ddc4))).get 35 16 21 (by decide) cf28fa00bd410d000

theorem s58r2t1 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c8f2c62a25e79ddc4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cb1e785cf6f9b5273) (by decide)

def c503468d5ed0d4549 : Rule (edge c5fbc29a3788d6410) :=
  labelled_rule c5fbc29a3788d6410 c506505ea77394bb5 ce69e3c8c343e57c3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c08748bbd80058c8a) (by decide) (by decide)

theorem cdabb199d3b803793 : Universal (edge c5fbc29a3788d6410) 25 :=
  ScoreSeed.by_scores ([cc917e3faec3d9d66, c503468d5ed0d4549, c92d4777b0fd3c682] : List (Rule (edge c5fbc29a3788d6410))).get 25 11 15 (by decide) cf7d0b85159a4be82

theorem c8ec9e4f2042320fb : Universal (edge c983e893763fd3fee) 25 :=
  combine_pieces c983e893763fd3fee c5fbc29a3788d6410 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    25 2 (by exact @cdabb199d3b803793) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3ed49231c64f97a4 : Rule (edge c3c33d65895f5698c) :=
  labelled_rule c3c33d65895f5698c c506505ea77394bb5 c983e893763fd3fee ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c8ec9e4f2042320fb) (by decide) (by decide)

theorem c59d60a626cf028bd : Universal (edge c3c33d65895f5698c) 33 :=
  PortOrder.by_crossing ([c3ed49231c64f97a4] : List (Rule (edge c3c33d65895f5698c))).get ([c310dc85a91689a31, c6db3b6e8960ae0fa] : List (PortOrder.Rule (edge c3c33d65895f5698c))).get 33 16 (by decide) (by decide) (by decide)

theorem s58r0t2 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c3c33d65895f5698c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c59d60a626cf028bd) (by decide)

theorem c0d93311304f6daf9 : Universal (edge c396befb880403e3f) 26 :=
  ScoreSeed.by_scores ([c55461a02050839d7, c3f42f472a3401cce, c9c83ca48bccc2ae7] : List (Rule (edge c396befb880403e3f))).get 26 11 15 (by decide) c84ebb93d9dd37e4c

theorem c8cd01853b5fe45d2 : Universal (edge c6e73f10e57d78b19) 26 :=
  combine_pieces c6e73f10e57d78b19 c396befb880403e3f c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @c0d93311304f6daf9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cb9c00dea3a5792ac : Rule (edge c2645e69964958611) :=
  labelled_rule c2645e69964958611 c506505ea77394bb5 c6e73f10e57d78b19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c8cd01853b5fe45d2) (by decide) (by decide)

theorem c60989b5f606a9ec6 : Universal (edge c2645e69964958611) 35 :=
  PortOrder.by_crossing ([cb9c00dea3a5792ac] : List (Rule (edge c2645e69964958611))).get ([cc32015879bfc3b49, cadd5df025c0f51be] : List (PortOrder.Rule (edge c2645e69964958611))).get 35 17 (by decide) (by decide) (by decide)

theorem s58r1t2 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c2645e69964958611 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c60989b5f606a9ec6) (by decide)

theorem c6f2bbd061fdf2fb9 : Universal (edge c36fbcc6073ab32a0) 18 :=
  by_window ([c72803eada85e40e7, c1f442cface9016df] : List (Rule (edge c36fbcc6073ab32a0))).get 18 0 8 (by decide) (by decide)

theorem c73924f4b89629c02 : Universal (edge cd3acafccfa389e6a) 18 :=
  combine_pieces cd3acafccfa389e6a c36fbcc6073ab32a0 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c6f2bbd061fdf2fb9) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cdeae927072f7bd68 : Rule (edge c0df5160dfe9872b5) :=
  labelled_rule c0df5160dfe9872b5 c506505ea77394bb5 cd3acafccfa389e6a ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c73924f4b89629c02) (by decide) (by decide)

theorem c7857773042b5002d : Universal (edge c0df5160dfe9872b5) 22 :=
  by_window ([c8059595fd700b5cd, cdeae927072f7bd68] : List (Rule (edge c0df5160dfe9872b5))).get 22 0 11 (by decide) (by decide)

def c92fc428be11fbd41 : Rule (edge c3a01ae4666f92916) :=
  labelled_rule c3a01ae4666f92916 c506505ea77394bb5 c0df5160dfe9872b5 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c7857773042b5002d) (by decide) (by decide)

theorem c7c599c39d9bdfc3a : Universal (edge c3a01ae4666f92916) 27 :=
  ScoreSeed.by_scores ([c45c307ac74f934a1, c5777f747a1fa8737, c92fc428be11fbd41] : List (Rule (edge c3a01ae4666f92916))).get 27 12 15 (by decide) c002929e794e5a7cf

theorem cd7a4fd6904e3adde : Universal (edge c62c1c0c45f57f2ef) 27 :=
  combine_pieces c62c1c0c45f57f2ef c3a01ae4666f92916 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    27 2 (by exact @c7c599c39d9bdfc3a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c44c2f03a3e0034e7 : Rule (edge c2b150765592879c9) :=
  labelled_rule c2b150765592879c9 c506505ea77394bb5 c62c1c0c45f57f2ef ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @cd7a4fd6904e3adde) (by decide) (by decide)

theorem c6c870bf4baa70c0f : Universal (edge c2b150765592879c9) 35 :=
  PortOrder.by_crossing ([c44c2f03a3e0034e7] : List (Rule (edge c2b150765592879c9))).get ([c66fc779b7fb9f18f, cad983d62d5c9f79e] : List (PortOrder.Rule (edge c2b150765592879c9))).get 35 17 (by decide) (by decide) (by decide)

theorem s58r0t3 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c2b150765592879c9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c6c870bf4baa70c0f) (by decide)

theorem s58proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true r t)
    (29+2*r+2*t+s58cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s58cost r t)
  unfold s58cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r1t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s58r0t3 R ht
  exact s58tail r t _ (by omega) (by omega) R ht

noncomputable def s58 : SingleCatalog.Site :=
  ⟨"c16-133620866",c9c8008e588f0271f,12,true,s58cost,1,s58cap,fun r t => by exact @s58proved r t⟩

theorem cd3c3250f3062feeb : Universal (edge c0021955d27fb4c84) 20 :=
  ScoreSeed.by_scores ([cc0a72311f054bf6a, cf23f89ace05dcefa] : List (Rule (edge c0021955d27fb4c84))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c0021955d27fb4c84) (E:=edge c28edfa89f4fa8573) (by decide) c673213524d20edd6 (by decide))

theorem s110tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s110coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd969ad7c89f13183)) (p:=8) (edge c0021955d27fb4c84) {0} 3 ⟨s110labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c0021955d27fb4c84) {0} (by exact @cd3c3250f3062feeb)
    (by omega) (by decide) (fun h => by exact @s110pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cfd3fb1451c794118 : Universal (edge cc31a505e2b206a02) 20 :=
  LeafCertificates.relabel cc31a505e2b206a02 c6a813629ee11dfd2 ([1, 0, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9, 12]).get false (by decide) (by decide) (by exact @c24053b62b5b1e35c) (by decide)

theorem c9028dd40f2e670e8 : Universal (edge c36b181682f7c6ad9) 20 :=
  combine_pieces c36b181682f7c6ad9 cc31a505e2b206a02 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 4 (by exact @cfd3fb1451c794118) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c731cd632407a80d1 : Rule (edge c27eefc3ff07de0e9) :=
  labelled_rule c27eefc3ff07de0e9 c506505ea77394bb5 c36b181682f7c6ad9 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c9028dd40f2e670e8) (by decide) (by decide)

theorem cc4fdd8431dd18544 : Universal (edge c27eefc3ff07de0e9) 31 :=
  ScoreSeed.by_scores ([cc2ec48b697cf65f7, c731cd632407a80d1] : List (Rule (edge c27eefc3ff07de0e9))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c27eefc3ff07de0e9) (E:=edge ceae7f201ed30c37e) (by decide) cba7aaabe6697f64a (by decide))

theorem s110r1t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 1 0) 31 :=
  SingleCatalog.placed _ c27eefc3ff07de0e9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc4fdd8431dd18544) (by decide)

theorem c95330a5492a49793 : Universal (edge c37d569322e10de8e) 21 :=
  LeafCertificates.relabel c37d569322e10de8e cb98c164bdf59d50c ([1, 0, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13]).get false (by decide) (by decide) (by exact @c8c885729ea285d10) (by decide)

theorem cb201dedfdbf77307 : Universal (edge c3111df61c0a5a80c) 21 :=
  combine_pieces c3111df61c0a5a80c c37d569322e10de8e ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 4 (by exact @c95330a5492a49793) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c4c818731d96d1da0 : Rule (edge cc0744dfb9e2da98f) :=
  labelled_rule cc0744dfb9e2da98f c506505ea77394bb5 c3111df61c0a5a80c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cb201dedfdbf77307) (by decide) (by decide)

def c2618432118c6553b : Rule (edge cc0744dfb9e2da98f) :=
  labelled_rule cc0744dfb9e2da98f c23c160a343dda29e c0021955d27fb4c84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @cd3c3250f3062feeb) (by decide) (by decide)

theorem c319633cd742827b3 : Universal (edge cc0744dfb9e2da98f) 33 :=
  ScoreSeed.by_scores ([c6bddd1355acef597, c4c818731d96d1da0, c2618432118c6553b] : List (Rule (edge cc0744dfb9e2da98f))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge cc0744dfb9e2da98f) (E:=edge ce7c3942fbf8f9b81) (by decide) c571e76f43205dc4d (by decide))

theorem s110r2t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 2 0) 33 :=
  SingleCatalog.placed _ cc0744dfb9e2da98f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c319633cd742827b3) (by decide)

theorem c648aefcf43c6de10 : Universal (edge c13e412a2160d9fd2) 22 :=
  LeafCertificates.relabel c13e412a2160d9fd2 c53ceb4532f408bd7 ([1, 0, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14]).get false (by decide) (by decide) (by exact @c81943868d5939d9e) (by decide)

theorem c15601657361f6d2b : Universal (edge c3a4e611b0b011762) 22 :=
  combine_pieces c3a4e611b0b011762 c13e412a2160d9fd2 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    22 4 (by exact @c648aefcf43c6de10) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cd5f7f9f9ecbc053a : Rule (edge c98be5625177f7c7d) :=
  labelled_rule c98be5625177f7c7d c506505ea77394bb5 c3a4e611b0b011762 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c15601657361f6d2b) (by decide) (by decide)

def c26763ff4ffc85ef6 : Rule (edge c98be5625177f7c7d) :=
  labelled_rule c98be5625177f7c7d c610b7f39ce6e06a1 c0021955d27fb4c84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @cd3c3250f3062feeb) (by decide) (by decide)

theorem cbb208d12168ad4c6 : Universal (edge c98be5625177f7c7d) 35 :=
  ScoreSeed.by_scores ([c5314b36d2b1c9c38, cd5f7f9f9ecbc053a, c26763ff4ffc85ef6] : List (Rule (edge c98be5625177f7c7d))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge c98be5625177f7c7d) (E:=edge cc15120d5b04240ae) (by decide) c62177db33be497ab (by decide))

theorem s110r3t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 3 0) 35 :=
  SingleCatalog.placed _ c98be5625177f7c7d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cbb208d12168ad4c6) (by decide)

theorem c77e7708f4b2e5b50 : Universal (edge c18d4cf7f086e720d) 25 :=
  by_window ([cd3a7d065d2b8a88a, c0c5039fb2ba8b172] : List (Rule (edge c18d4cf7f086e720d))).get 25 3 10 (by decide) (by decide)

theorem cfe0cd12615c5b8f1 : Universal (edge cabe4885974d44fcc) 25 :=
  combine_pieces cabe4885974d44fcc c18d4cf7f086e720d ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 4 (by exact @c77e7708f4b2e5b50) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def c464f53f28d834b26 : Rule (edge cbe8e4d010d6a1335) :=
  labelled_rule cbe8e4d010d6a1335 c506505ea77394bb5 cabe4885974d44fcc ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cfe0cd12615c5b8f1) (by decide) (by decide)

def c24aa341d169f5360 : Rule (edge cbe8e4d010d6a1335) :=
  labelled_rule cbe8e4d010d6a1335 c8fc51f7eb37c7936 c0021955d27fb4c84 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 20 (by exact @c9a42a21c55c730d0) (by exact @cd3c3250f3062feeb) (by decide) (by decide)

theorem c955e6726ca4331a4 : Universal (edge cbe8e4d010d6a1335) 37 :=
  ScoreSeed.by_scores ([c9d469830c8fac744, c464f53f28d834b26, c24aa341d169f5360] : List (Rule (edge cbe8e4d010d6a1335))).get 37 17 19 (by decide) (PortOrder.turn_middle (D:=edge cbe8e4d010d6a1335) (E:=edge c1e8056271f5af428) (by decide) c5e9120d0daaf5590 (by decide))

theorem s110r4t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true 4 0) 37 :=
  SingleCatalog.placed _ cbe8e4d010d6a1335 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c955e6726ca4331a4) (by decide)

theorem s110proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true r t)
    (29+2*r+2*t+s110cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd969ad7c89f13183) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s110cost r t)
  unfold s110cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s110r0t2 R ht
  exact s110tail r t _ (by omega) (by omega) R ht

noncomputable def s110 : SingleCatalog.Site :=
  ⟨"c16-328613542",cd969ad7c89f13183,8,true,s110cost,1,s110cap,fun r t => by exact @s110proved r t⟩

theorem s111tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s111coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd969ad7c89f13183)) (p:=12) (edge c0021955d27fb4c84) {0} 3 ⟨s111labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c0021955d27fb4c84) {0} (by exact @cd3c3250f3062feeb)
    (by omega) (by decide) (fun h => by exact @s111pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s111r1t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c27eefc3ff07de0e9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc4fdd8431dd18544) (by decide)

theorem s111r2t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 2 0) 33 :=
  SingleCatalog.placed _ cc0744dfb9e2da98f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c319633cd742827b3) (by decide)

theorem s111r3t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c98be5625177f7c7d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @cbb208d12168ad4c6) (by decide)

theorem s111r4t0 : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cbe8e4d010d6a1335 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c955e6726ca4331a4) (by decide)

theorem s111proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true r t)
    (29+2*r+2*t+s111cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd969ad7c89f13183) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s111cost r t)
  unfold s111cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s111r0t2 R ht
  exact s111tail r t _ (by omega) (by omega) R ht

noncomputable def s111 : SingleCatalog.Site :=
  ⟨"c16-328613542",cd969ad7c89f13183,12,true,s111cost,1,s111cap,fun r t => by exact @s111proved r t⟩

theorem c928f51d40adfa310 : Universal (edge ce58fa046026ab4ba) 24 :=
  LeafCertificates.relabel ce58fa046026ab4ba c59d2306a7aac9b25 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @c945dd72e6360791e) (by decide)

theorem s116pruned (j e : ℕ) (small : 12+j<20) (enough : s116coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cb9c76107cb1cc822) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce58fa046026ab4ba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c928f51d40adfa310) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbbeb02c5b8ccac1c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9ee521601ee181b7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1a48fe4be049ce87 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce1e0d98e99e801bc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc85822e165b0039d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7b10dfba45fc91f1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95d23abb66a733fe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb41af22ef0d42d11) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7af7f03ec116515c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c37d8ef0e5eebf515) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8481a554cc676213 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c028741b7b39ad98a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c00991c17944c1944 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cba50cad79fe07d18) (by omega)

theorem s116tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s116coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c23db4e21bb41200c)) (p:=8) (edge cb9c76107cb1cc822) {0} 3 ⟨s116labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cb9c76107cb1cc822) {0} (by exact @c244a831b4e9e6f96)
    (by omega) (by decide) (fun h => by exact @s116pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c7c79846e607549a4 : Universal (edge cab99dc8f575c5472) 16 :=
  combine_pieces cab99dc8f575c5472 cc9998e00889b84bd cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @c324dcfa0114f2df1) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c9f913bd046446779 : Rule (edge c7ced9bfd099de8ee) :=
  labelled_rule c7ced9bfd099de8ee c506505ea77394bb5 cab99dc8f575c5472 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c7c79846e607549a4) (by decide) (by decide)

theorem c6842df982952d513 : Universal (edge c7ced9bfd099de8ee) 22 :=
  ScoreSeed.by_scores ([c5f0eed5e9496e62a, c9f913bd046446779, c183c2d413ad19897] : List (Rule (edge c7ced9bfd099de8ee))).get 22 10 13 (by decide) (PortOrder.turn_middle (D:=edge c7ced9bfd099de8ee) (E:=edge c776c43ab44b14f55) (by decide) cf430d97d0704c0cb (by decide))

theorem ce3910a2bc845d812 : Universal (edge c483c08cc9b204eb4) 22 :=
  combine_pieces c483c08cc9b204eb4 c7ced9bfd099de8ee c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 2 (by exact @c6842df982952d513) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c21a9dcb2d72b4bb2 : Rule (edge c23db4e21bb41200c) :=
  labelled_rule c23db4e21bb41200c c506505ea77394bb5 c483c08cc9b204eb4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ce3910a2bc845d812) (by decide) (by decide)

theorem ca8311300422f48bf : Universal (edge c40969ca73aafbdf0) 20 :=
  LeafCertificates.relabel c40969ca73aafbdf0 c45e22c9961d0b44b ([1, 0, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @c39c344a968c4b3bc) (by decide)

def c0529c14196fc76fc : Rule (edge c23db4e21bb41200c) :=
  labelled_rule c23db4e21bb41200c c6908af8c87dfe9b6 c40969ca73aafbdf0 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @ca8311300422f48bf) (by decide) (by decide)

theorem c7b465f196fd21c98 : Universal (edge c23db4e21bb41200c) 29 :=
  ScoreSeed.by_scores ([c5e345df23ce0ce82, c21a9dcb2d72b4bb2, c0529c14196fc76fc] : List (Rule (edge c23db4e21bb41200c))).get 29 13 19 (by decide) (PortOrder.turn_middle (D:=edge c23db4e21bb41200c) (E:=edge ce1ed4295ea9c1380) (by decide) c30a1d156fd59306a (by decide))

theorem s116r0t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 0 0) 29 :=
  SingleCatalog.placed _ c23db4e21bb41200c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c7b465f196fd21c98) (by decide)

def ccf769034aab9a61c : Rule (edge cb7e1d8f2e9bb3598) :=
  labelled_rule cb7e1d8f2e9bb3598 c6908af8c87dfe9b6 cc31a505e2b206a02 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @cfd3fb1451c794118) (by decide) (by decide)

def ced90350bf22c88ef : Rule (edge c088f474d997f596e) :=
  labelled_rule c088f474d997f596e c506505ea77394bb5 ce8a930399b27cd17 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cf719e12bbee84525) (by decide) (by decide)

theorem c18fee7fcec684aaa : Universal (edge c088f474d997f596e) 24 :=
  ScoreSeed.by_scores ([cc80d56eb24d8ecfb, ced90350bf22c88ef, cf27f82cb4190fba6] : List (Rule (edge c088f474d997f596e))).get 24 11 13 (by decide) (PortOrder.turn_middle (D:=edge c088f474d997f596e) (E:=edge c1a7b9348b38fdd03) (by decide) c446bd5576084c7c2 (by decide))

theorem c23b1567ae2c87e22 : Universal (edge c856ac501f4cd4888) 24 :=
  combine_pieces c856ac501f4cd4888 c088f474d997f596e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    24 2 (by exact @c18fee7fcec684aaa) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c5b2d1682042597fe : Rule (edge cb7e1d8f2e9bb3598) :=
  labelled_rule cb7e1d8f2e9bb3598 c506505ea77394bb5 c856ac501f4cd4888 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c23b1567ae2c87e22) (by decide) (by decide)

theorem cc3282e4cc5569a6e : Universal (edge cb7e1d8f2e9bb3598) 31 :=
  ScoreSeed.by_scores ([cd8adae886129c960, ccf769034aab9a61c, c5b2d1682042597fe] : List (Rule (edge cb7e1d8f2e9bb3598))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge cb7e1d8f2e9bb3598) (E:=edge c8addbd228e72bd57) (by decide) c347acf8c785ce7a9 (by decide))

theorem s116r1t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 1 0) 31 :=
  SingleCatalog.placed _ cb7e1d8f2e9bb3598 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc3282e4cc5569a6e) (by decide)

def c4ff1dea7fcccae06 : Rule (edge c37a6a85b439e94e4) :=
  labelled_rule c37a6a85b439e94e4 c6908af8c87dfe9b6 c37d569322e10de8e ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    4 21 (by exact @cad6b16d14ebaaee9) (by exact @c95330a5492a49793) (by decide) (by decide)

theorem cb376821db6671793 : Universal (edge c09522b0caf773325) 18 :=
  combine_pieces c09522b0caf773325 c634242b3904eae3c cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c3dc91a2b3057325e) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c5beb6ad973c8ab73 : Rule (edge ce6afeaf96da2deb3) :=
  labelled_rule ce6afeaf96da2deb3 c506505ea77394bb5 c09522b0caf773325 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cb376821db6671793) (by decide) (by decide)

theorem c1fd9f7204ba68a3a : Universal (edge ce6afeaf96da2deb3) 26 :=
  ScoreSeed.by_scores ([cbefdf46d868a5b19, c5beb6ad973c8ab73, c2dba5fbbc9760264] : List (Rule (edge ce6afeaf96da2deb3))).get 26 12 13 (by decide) (PortOrder.turn_middle (D:=edge ce6afeaf96da2deb3) (E:=edge c15f39fbfd931620e) (by decide) cfeb0c354fa12a4a6 (by decide))

theorem c437adb1b2150d14a : Universal (edge c40adb06b3f41f7d8) 26 :=
  combine_pieces c40adb06b3f41f7d8 ce6afeaf96da2deb3 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    26 2 (by exact @c1fd9f7204ba68a3a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ca61791f2c7878f10 : Rule (edge c37a6a85b439e94e4) :=
  labelled_rule c37a6a85b439e94e4 c506505ea77394bb5 c40adb06b3f41f7d8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c437adb1b2150d14a) (by decide) (by decide)

def c8841b3b6e244778f : Rule (edge c37a6a85b439e94e4) :=
  labelled_rule c37a6a85b439e94e4 c23c160a343dda29e cb9c76107cb1cc822 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @c244a831b4e9e6f96) (by decide) (by decide)

theorem c63791c39322fbd33 : Universal (edge c37a6a85b439e94e4) 33 :=
  ScoreSeed.by_scores ([ccc7ed6fc66d64486, c4ff1dea7fcccae06, ca61791f2c7878f10, c8841b3b6e244778f] : List (Rule (edge c37a6a85b439e94e4))).get 33 15 19 (by decide) (PortOrder.turn_middle (D:=edge c37a6a85b439e94e4) (E:=edge c6d5a926eb21c02ad) (by decide) cc1fe26502fd4720a (by decide))

theorem s116r2t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 2 0) 33 :=
  SingleCatalog.placed _ c37a6a85b439e94e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c63791c39322fbd33) (by decide)

def c0ffcd88da73c2d2c : Rule (edge cafdaa3fba1523bf6) :=
  labelled_rule cafdaa3fba1523bf6 c6908af8c87dfe9b6 c13e412a2160d9fd2 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    4 22 (by exact @cad6b16d14ebaaee9) (by exact @c648aefcf43c6de10) (by decide) (by decide)

theorem ca5e07df29f23a247 : Universal (edge cbbeb5c0d38295913) 20 :=
  combine_pieces cbbeb5c0d38295913 c35fc58f858625656 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c87ebdfad9f18e15c) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cb1e8db2c9d0c13bc : Rule (edge c5c58f4eca1e595b4) :=
  labelled_rule c5c58f4eca1e595b4 c506505ea77394bb5 cbbeb5c0d38295913 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ca5e07df29f23a247) (by decide) (by decide)

theorem cda4260d3b571aea4 : Universal (edge c5c58f4eca1e595b4) 28 :=
  by_window ([cb1e8db2c9d0c13bc, c1f3b28eacec28a48] : List (Rule (edge c5c58f4eca1e595b4))).get 28 0 14 (by decide) (by decide)

theorem c56018b91f380045a : Universal (edge cb167125359256bac) 28 :=
  combine_pieces cb167125359256bac c5c58f4eca1e595b4 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    28 2 (by exact @cda4260d3b571aea4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c12b9dac76750fd98 : Rule (edge cafdaa3fba1523bf6) :=
  labelled_rule cafdaa3fba1523bf6 c506505ea77394bb5 cb167125359256bac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @c56018b91f380045a) (by decide) (by decide)

def c5d27679258b8ec0d : Rule (edge cafdaa3fba1523bf6) :=
  labelled_rule cafdaa3fba1523bf6 c610b7f39ce6e06a1 cb9c76107cb1cc822 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3, .inl 4, .inl 5]).get
    6 20 (by exact @c3ce7e2d578d5b7e1) (by exact @c244a831b4e9e6f96) (by decide) (by decide)

theorem ce1b2ff7fe3925700 : Universal (edge cafdaa3fba1523bf6) 35 :=
  ScoreSeed.by_scores ([c09242a01cbe6794a, c0ffcd88da73c2d2c, c12b9dac76750fd98, c5d27679258b8ec0d] : List (Rule (edge cafdaa3fba1523bf6))).get 35 16 19 (by decide) (PortOrder.turn_middle (D:=edge cafdaa3fba1523bf6) (E:=edge c005f4afa514e7262) (by decide) c02a727836427382d (by decide))

theorem s116r3t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 3 0) 35 :=
  SingleCatalog.placed _ cafdaa3fba1523bf6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce1b2ff7fe3925700) (by decide)

theorem ce561dcc601cf6e9d : Universal (edge c303d007a884213b9) 17 :=
  combine_pieces c303d007a884213b9 c26f56f51a2781e48 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 2 (by exact @c3beb86735f4c31b1) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def ccf230294cb410859 : Rule (edge c677ac3e389c03a6d) :=
  labelled_rule c677ac3e389c03a6d c506505ea77394bb5 c303d007a884213b9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ce561dcc601cf6e9d) (by decide) (by decide)

theorem cce20910ac41b2b0b : Universal (edge c677ac3e389c03a6d) 23 :=
  ScoreSeed.by_scores ([c7fc9f7e7707966f0, ccf230294cb410859, ca96aca591600e56f] : List (Rule (edge c677ac3e389c03a6d))).get 23 10 13 (by decide) (PortOrder.turn_middle (D:=edge c677ac3e389c03a6d) (E:=edge c5d93c805b2ad96fa) (by decide) c89d97bbd07e86828 (by decide))

theorem c5128a8c93abb5e3a : Universal (edge c2a31880b69a462cc) 23 :=
  combine_pieces c2a31880b69a462cc c677ac3e389c03a6d c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    23 2 (by exact @cce20910ac41b2b0b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd5f6d2853a7ed144 : Rule (edge c6ea6dd7b134a038f) :=
  labelled_rule c6ea6dd7b134a038f c506505ea77394bb5 c2a31880b69a462cc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c5128a8c93abb5e3a) (by decide) (by decide)

def c16b7d8d64c6a4d3c : Rule (edge c772966177a40fc07) :=
  labelled_rule c772966177a40fc07 c506505ea77394bb5 c3f90e546cd44a592 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c15953b5bea4af2b6) (by decide) (by decide)

theorem c5ca852534c9e5d09 : Universal (edge c772966177a40fc07) 20 :=
  by_window ([c72612ad116cc95f5, c16b7d8d64c6a4d3c] : List (Rule (edge c772966177a40fc07))).get 20 0 10 (by decide) (by decide)

def c2ba8d56babdf6faf : Rule (edge c6ea6dd7b134a038f) :=
  labelled_rule c6ea6dd7b134a038f c6908af8c87dfe9b6 c772966177a40fc07 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 20 (by exact @cad6b16d14ebaaee9) (by exact @c5ca852534c9e5d09) (by decide) (by decide)

theorem c16d94df6631ea1e7 : Universal (edge c6ea6dd7b134a038f) 31 :=
  ScoreSeed.by_scores ([c33dfe7e054b3b2e2, cd5f6d2853a7ed144, c2ba8d56babdf6faf] : List (Rule (edge c6ea6dd7b134a038f))).get 31 14 19 (by decide) (PortOrder.turn_middle (D:=edge c6ea6dd7b134a038f) (E:=edge c67f45c5271131649) (by decide) c815092ef14e7c06e (by decide))

theorem s116r0t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 0 1) 31 :=
  SingleCatalog.placed _ c6ea6dd7b134a038f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c16d94df6631ea1e7) (by decide)

def cac7492574946d8ef : Rule (edge c31841be84d2d363e) :=
  labelled_rule c31841be84d2d363e c506505ea77394bb5 cc004f38c12b9dcd3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cdf40e5b681b08c19) (by decide) (by decide)

theorem c2e1671bc4ba5749a : Universal (edge c31841be84d2d363e) 24 :=
  ScoreSeed.by_scores ([c4e3d9d2b4983d71e, c29a404daced513a8, cac7492574946d8ef] : List (Rule (edge c31841be84d2d363e))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge c31841be84d2d363e) (E:=edge cd31bc4feacb591e9) (by decide) cba41e4a03bd08661 (by decide))

theorem caa60ab1865a4162e : Universal (edge c7222dd29d29594b3) 24 :=
  combine_pieces c7222dd29d29594b3 c31841be84d2d363e c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @c2e1671bc4ba5749a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c920ffec2d9fb8d6a : Rule (edge cd97eb8830bffe79c) :=
  labelled_rule cd97eb8830bffe79c c506505ea77394bb5 c7222dd29d29594b3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @caa60ab1865a4162e) (by decide) (by decide)

theorem ced1efa1b8cf1bbe6 : Universal (edge cfa24837b7d91c34c) 20 :=
  combine_pieces cfa24837b7d91c34c cb9c76107cb1cc822 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c244a831b4e9e6f96) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf2814d800c6ed1da : Rule (edge cd97eb8830bffe79c) :=
  labelled_rule cd97eb8830bffe79c c4038fb9b25c265fd cfa24837b7d91c34c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 20 (by exact @cc08c759421f57f75) (by exact @ced1efa1b8cf1bbe6) (by decide) (by decide)

theorem cf9df9636fdc501af : Universal (edge cd97eb8830bffe79c) 33 :=
  ScoreSeed.by_scores ([c630f2410fa3b8621, c920ffec2d9fb8d6a, cf2814d800c6ed1da] : List (Rule (edge cd97eb8830bffe79c))).get 33 15 19 (by decide) c3ec11a4f2a2299f1

theorem s116r1t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 1 1) 33 :=
  SingleCatalog.placed _ cd97eb8830bffe79c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf9df9636fdc501af) (by decide)

def cd7713ab698398098 : Rule (edge c815d6c09dc03e3ff) :=
  labelled_rule c815d6c09dc03e3ff c23c160a343dda29e cfa24837b7d91c34c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3, .inl 4]).get
    5 20 (by exact @c3eac7d81e22cfc6b) (by exact @ced1efa1b8cf1bbe6) (by decide) (by decide)

theorem c6f47f8c608960c1a : Universal (edge c37b3bdc0f6eaeafa) 20 :=
  combine_pieces c37b3bdc0f6eaeafa c7c46064d974799f3 cf6e31052a120d75e ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @cc2432c5b332a6e53) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c2d5ff40d85c60c12 : Rule (edge c63b97bf6e1889c1d) :=
  labelled_rule c63b97bf6e1889c1d c506505ea77394bb5 c37b3bdc0f6eaeafa ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c6f47f8c608960c1a) (by decide) (by decide)

theorem cd73402c7f903a0d3 : Universal (edge c63b97bf6e1889c1d) 26 :=
  ScoreSeed.by_scores ([c495edcb4ecbf739f, c2e3787d99ebf45d7, c2d5ff40d85c60c12] : List (Rule (edge c63b97bf6e1889c1d))).get 26 11 13 (by decide) (PortOrder.turn_middle (D:=edge c63b97bf6e1889c1d) (E:=edge c7f55f90c3006b335) (by decide) c56fba9476790ada6 (by decide))

theorem cab6444f9f6366b58 : Universal (edge c95eb0afecfa9bf69) 26 :=
  combine_pieces c95eb0afecfa9bf69 c63b97bf6e1889c1d c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 2 (by exact @cd73402c7f903a0d3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c214137bd140dfffc : Rule (edge c815d6c09dc03e3ff) :=
  labelled_rule c815d6c09dc03e3ff c506505ea77394bb5 c95eb0afecfa9bf69 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cab6444f9f6366b58) (by decide) (by decide)

theorem cb9dcaada06ccf864 : Universal (edge c815d6c09dc03e3ff) 35 :=
  ScoreSeed.by_scores ([ce0e344f195830fef, cd7713ab698398098, c214137bd140dfffc] : List (Rule (edge c815d6c09dc03e3ff))).get 35 16 19 (by decide) c1c2b69cb6554a05a

theorem s116r2t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 2 1) 35 :=
  SingleCatalog.placed _ c815d6c09dc03e3ff (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cb9dcaada06ccf864) (by decide)

theorem c395b82df223f9a51 : Universal (edge c7674524bfe904b4f) 21 :=
  by_window ([c1b5afc169cdc063c, c37ec90cc74a604a8] : List (Rule (edge c7674524bfe904b4f))).get 21 0 10 (by decide) (by decide)

def c296f5e2b1623a8ac : Rule (edge c9a9ab639e6a91a08) :=
  labelled_rule c9a9ab639e6a91a08 c506505ea77394bb5 c7674524bfe904b4f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c395b82df223f9a51) (by decide) (by decide)

theorem cb092c368fb815da4 : Universal (edge c9a9ab639e6a91a08) 24 :=
  ScoreSeed.by_scores ([c985101b722a6678c, cd2cb8b052aa1f57e, c296f5e2b1623a8ac] : List (Rule (edge c9a9ab639e6a91a08))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge c9a9ab639e6a91a08) (E:=edge c31c6db7338dfbf99) (by decide) ccb2bc8eb8d439633 (by decide))

theorem c884c68bb1ac4aa75 : Universal (edge ca311ceb7cc626efe) 24 :=
  combine_pieces ca311ceb7cc626efe c9a9ab639e6a91a08 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    24 2 (by exact @cb092c368fb815da4) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c7fc7a188418e69a5 : Rule (edge c6889137cb2ac0a9e) :=
  labelled_rule c6889137cb2ac0a9e c506505ea77394bb5 ca311ceb7cc626efe ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c884c68bb1ac4aa75) (by decide) (by decide)

theorem c9cbfa443c222c80c : Universal (edge c6889137cb2ac0a9e) 33 :=
  PortOrder.by_crossing ([c7fc7a188418e69a5] : List (Rule (edge c6889137cb2ac0a9e))).get ([cf84677f52262f34b, c7ae6d47f12723e1a] : List (PortOrder.Rule (edge c6889137cb2ac0a9e))).get 33 16 (by decide) (by decide) (by decide)

theorem s116r0t2 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true 0 2) 33 :=
  SingleCatalog.placed _ c6889137cb2ac0a9e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c9cbfa443c222c80c) (by decide)

theorem s116proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true r t)
    (29+2*r+2*t+s116cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c23db4e21bb41200c) 8 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s116cost r t)
  unfold s116cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s116r0t2 R ht
  exact s116tail r t _ (by omega) (by omega) R ht

noncomputable def s116 : SingleCatalog.Site :=
  ⟨"c16-328613582",c23db4e21bb41200c,8,true,s116cost,1,s116cap,fun r t => by exact @s116proved r t⟩

theorem s117pruned (j e : ℕ) (small : 12+j<20) (enough : s117coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cb9c76107cb1cc822) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce58fa046026ab4ba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c928f51d40adfa310) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbbeb02c5b8ccac1c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c9ee521601ee181b7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1a48fe4be049ce87 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce1e0d98e99e801bc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc85822e165b0039d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7b10dfba45fc91f1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95d23abb66a733fe (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb41af22ef0d42d11) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7af7f03ec116515c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c37d8ef0e5eebf515) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8481a554cc676213 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c028741b7b39ad98a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c00991c17944c1944 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cba50cad79fe07d18) (by omega)

theorem s117tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s117coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c23db4e21bb41200c)) (p:=12) (edge cb9c76107cb1cc822) {0} 3 ⟨s117labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cb9c76107cb1cc822) {0} (by exact @c244a831b4e9e6f96)
    (by omega) (by decide) (fun h => by exact @s117pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s117r0t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c23db4e21bb41200c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c7b465f196fd21c98) (by decide)

theorem s117r1t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 1 0) 31 :=
  SingleCatalog.placed _ cb7e1d8f2e9bb3598 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc3282e4cc5569a6e) (by decide)

theorem s117r2t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c37a6a85b439e94e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c63791c39322fbd33) (by decide)

theorem s117r3t0 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cafdaa3fba1523bf6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ce1b2ff7fe3925700) (by decide)

theorem s117r0t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c6ea6dd7b134a038f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c16d94df6631ea1e7) (by decide)

theorem s117r1t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cd97eb8830bffe79c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cf9df9636fdc501af) (by decide)

theorem s117r2t1 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c815d6c09dc03e3ff (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cb9dcaada06ccf864) (by decide)

theorem s117r0t2 : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c6889137cb2ac0a9e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c9cbfa443c222c80c) (by decide)

theorem s117proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true r t)
    (29+2*r+2*t+s117cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c23db4e21bb41200c) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s117cost r t)
  unfold s117cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r3t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s117r0t2 R ht
  exact s117tail r t _ (by omega) (by omega) R ht

noncomputable def s117 : SingleCatalog.Site :=
  ⟨"c16-328613582",c23db4e21bb41200c,12,true,s117cost,1,s117cap,fun r t => by exact @s117proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

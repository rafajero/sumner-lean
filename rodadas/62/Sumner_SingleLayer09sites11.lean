import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x10
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x03
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00
import Sumner_SingleLayer08shared

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem s0pruned (j e : ℕ) (small : 12+j<22) (enough : s0coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c65efccb4bcdfd319) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb1cb73d5f9caf19a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @cac88af3a64bc5a95) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce097acd6d3a21f6e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c41ceccecc07791b5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3efbd864916ee21e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c8e6dccd93258fc6b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c69dc09836ef9e152 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c0caa5e6f20f74889) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5e41758cdbbb02cc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c38b858e92810ce94) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca50358152181b921 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c17ad16c568288b29) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc74847346cb5a408 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c3a109b1a0a99b256) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c190c0b3668904028 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c66d6af724a1ed553) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9e17c93032be4104 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c95a6eb99c45f38ba) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd94c677547bf88b8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ca6bbfcdc3390f9fb) (by omega)

theorem s0tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s0coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c6e3aef26e7d01523)) (p:=12) (edge c65efccb4bcdfd319) {11} 3 ⟨s0labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c65efccb4bcdfd319) {11} (by exact @c81d90627482e3008)
    (by omega) (by decide) (fun h => by exact @s0pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s0r5t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 5 0) 39 :=
  SingleCatalog.placed _ cd6eab29d18b0e82a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cc75890abd4f4577d) (by decide)

def c8ffe1ab8d2629201 : Rule (edge ca7d7b5c7de5c48df) :=
  labelled_rule ca7d7b5c7de5c48df c506505ea77394bb5 c0e036d733df9634f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 28 (by exact @c7227043c9b76d235) (by exact @cfc942d5099a9487b) (by decide) (by decide)

theorem c6e494006250e1085 : Universal (edge ca7d7b5c7de5c48df) 41 :=
  by_window ([c8ffe1ab8d2629201, c849d04c194e28953, cf1e2aeee56bee129] : List (Rule (edge ca7d7b5c7de5c48df))).get 41 0 20 (by decide) (by decide)

theorem s0r6t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 6 0) 41 :=
  SingleCatalog.placed _ ca7d7b5c7de5c48df (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c6e494006250e1085) (by decide)

theorem cf0d6fc1d73a36d0a : Universal (edge c96fdc459974ec947) 39 :=
  ScoreSeed.by_scores ([c859fd0039cbbaf21, cc728bb51a11d9a84, cf7c3affb872fda46, c23637b018737993a] : List (Rule (edge c96fdc459974ec947))).get 39 18 19 (by decide) cb27bea2dbdea46f1

theorem s0r4t1 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c96fdc459974ec947 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cf0d6fc1d73a36d0a) (by decide)

theorem s0proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true r t)
    (29+2*r+2*t+s0cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s0cost r t)
  unfold s0cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s0r0t3 R ht
  exact s0tail r t _ (by omega) (by omega) R ht

noncomputable def s0 : SingleCatalog.Site :=
  ⟨"c16-013955701",c6e3aef26e7d01523,12,true,s0cost,0,s0cap,fun r t => by exact @s0proved r t⟩

theorem s8pruned (j e : ℕ) (small : 12+j<20) (enough : s8coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cb5e1a7131de6701f) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc776aedf8fb66b88 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c39ccc2d4561b92e2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c61cbc5efe7748c63 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cae55055afb70aede) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cca7317c7609d3f9a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c749a335a2af3ee82) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4e4e0a1e03da7379 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdae420c8599665fa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6a11eff38a189cb9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ca8c284d51f3accf1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95f282e37bf27434 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c0a37834192ec02cb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c05eed4704eca4655 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c7f6189414f511e63) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8ee1b251b136af15 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c41051189394fb2ee) (by omega)

theorem s8tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s8coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cd750eea381e97f3d)) (p:=12) (edge cb5e1a7131de6701f) {0} 3 ⟨s8labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge cb5e1a7131de6701f) {0} (by exact @cabf53a0a6b0ecf6d)
    (by omega) (by decide) (fun h => by exact @s8pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

def c8175c01b78c6892e : Rule (edge cae5f687882174e67) :=
  labelled_rule cae5f687882174e67 c506505ea77394bb5 ced6eb7352d75cc33 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cd4c8ea67966236c6) (by decide) (by decide)

theorem c160c9b8b2570dfe4 : Universal (edge cae5f687882174e67) 22 :=
  by_window ([c80dac64ad1ac6cca, c8175c01b78c6892e, c9978adc083e1fb5e] : List (Rule (edge cae5f687882174e67))).get 22 0 11 (by decide) (by decide)

def c90a1827ef30a92fb : Rule (edge c3d6d71c16ffb0ae2) :=
  labelled_rule c3d6d71c16ffb0ae2 c506505ea77394bb5 cae5f687882174e67 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c160c9b8b2570dfe4) (by decide) (by decide)

theorem c1d4ec0d593b48207 : Universal (edge c3d6d71c16ffb0ae2) 25 :=
  by_window ([c7b95b3a9bb9008ac, c90a1827ef30a92fb, ce8fbeda74cd0aef1] : List (Rule (edge c3d6d71c16ffb0ae2))).get 25 0 11 (by decide) (by decide)

def cc601502eb655b86a : Rule (edge cd750eea381e97f3d) :=
  labelled_rule cd750eea381e97f3d c506505ea77394bb5 c3d6d71c16ffb0ae2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c1d4ec0d593b48207) (by decide) (by decide)

theorem c11fea7ff3fe35fa9 : Universal (edge cd750eea381e97f3d) 29 :=
  by_window ([c1219b9365f5d301c, cc601502eb655b86a, c1443d3370c66960a] : List (Rule (edge cd750eea381e97f3d))).get 29 0 13 (by decide) (by decide)

theorem s8r0t0 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cd750eea381e97f3d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c11fea7ff3fe35fa9) (by decide)

theorem s8r3t0 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 3 0) 35 :=
  SingleCatalog.placed _ cacd85bb0b8b486dc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c4a48dd315fde22db) (by decide)

theorem c9dbb0bc1f99c9b0e : Universal (edge cd9841a96f4deea89) 23 :=
  combine_pieces cd9841a96f4deea89 c83ac70284df2525c c7517c4eb6b9365ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    22 10 (by exact @c4ca831ab76e77f37) (by exact @c33502228f278a7e3) (by decide) (by decide)

def c40f7f4506a5276ae : Rule (edge cd564f6de9899d97e) :=
  labelled_rule cd564f6de9899d97e cd9841a96f4deea89 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    23 0 (by exact @c9dbb0bc1f99c9b0e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c25ddf299f71e275b : Universal (edge cd564f6de9899d97e) 37 :=
  by_window ([c40f7f4506a5276ae, c0ec30ceeb9122008] : List (Rule (edge cd564f6de9899d97e))).get 37 14 0 (by decide) (by decide)

theorem s8r4t0 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 4 0) 37 :=
  SingleCatalog.placed _ cd564f6de9899d97e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c25ddf299f71e275b) (by decide)

theorem s8r0t1 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c11015b07ac8e15b6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c9f67b20c7b414ba0) (by decide)

theorem s8r1t1 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 1 1) 33 :=
  SingleCatalog.placed _ caa1a5272e3e1e791 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c38f92ac5b25303e5) (by decide)

theorem s8r2t1 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c1e9ea36f37ef6f71 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cef2b5b969270e27d) (by decide)

theorem s8r0t2 : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c21476f6ec949543e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c5a98d913a4c3ec1a) (by decide)

theorem s8proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true r t)
    (29+2*r+2*t+s8cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cd750eea381e97f3d) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s8cost r t)
  unfold s8cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s8r0t2 R ht
  exact s8tail r t _ (by omega) (by omega) R ht

noncomputable def s8 : SingleCatalog.Site :=
  ⟨"c16-028354095",cd750eea381e97f3d,12,true,s8cost,1,s8cap,fun r t => by exact @s8proved r t⟩

theorem c7c035ef39c253772 : Universal (edge c124b9397d1f11647) 20 :=
  ScoreSeed.by_scores ([c319aac825f4573e9, c7e77c92d37935669] : List (Rule (edge c124b9397d1f11647))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge c124b9397d1f11647) (E:=edge cc9e403fabd418a60) (by decide) ca89085d8a7d9ada5 (by decide))

theorem s28tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s28coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge ce743d932832b32d2))) (p:=2) (edge c124b9397d1f11647) {1} 3 ⟨s28labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c124b9397d1f11647) {1} (by exact @c7c035ef39c253772)
    (by omega) (by decide) (fun h => by exact @s28pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem ce1c5caf6675c4486 : Universal (edge c598d322501826b70) 16 :=
  LeafCertificates.relabel c598d322501826b70 c00b1a30da68c93f8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).get true (by decide) (by decide) (by exact @ceee6868957c884e6) (by decide)

theorem c3dcdf9a3fff5de0c : Universal (edge c11fe1fe301b51e70) 16 :=
  combine_pieces c11fe1fe301b51e70 c598d322501826b70 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    16 6 (by exact @ce1c5caf6675c4486) (by exact @c7997240998929960) (by decide) (by decide)

def cc728cf5be5d7672b : Rule (edge ce743d932832b32d2) :=
  labelled_rule ce743d932832b32d2 c506505ea77394bb5 c11fe1fe301b51e70 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c3dcdf9a3fff5de0c) (by decide) (by decide)

theorem ca41babdc4dba5323 : Universal (edge ce743d932832b32d2) 29 :=
  ScoreSeed.by_scores ([cc728cf5be5d7672b, c3d8d409633dad8b4] : List (Rule (edge ce743d932832b32d2))).get 29 10 15 (by decide) ce4e7439ca7bb1647

theorem s28r0t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 0 0) 29 :=
  SingleCatalog.placed _ ce743d932832b32d2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ca41babdc4dba5323) (by decide)

theorem cc56c8d8a4b86829a : Universal (edge c56e1aabd65aaae8a) 31 :=
  ScoreSeed.by_scores ([c63be06bab23d8d14, c0a62c43fa419ad65] : List (Rule (edge c56e1aabd65aaae8a))).get 31 11 16 (by decide) c11a08ae678ee81db

theorem s28r1t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 1 0) 31 :=
  SingleCatalog.placed _ c56e1aabd65aaae8a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc56c8d8a4b86829a) (by decide)

theorem cb904677d16ea298d : Universal (edge c4b6fa92f23c6cc11) 18 :=
  combine_pieces c4b6fa92f23c6cc11 cd6f3b6234e71e056 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10, .inl 11]).get
    18 6 (by exact @c4f1aefc805c9a16c) (by exact @c7997240998929960) (by decide) (by decide)

def c117a7b31701afaca : Rule (edge c67666784e286c70d) :=
  labelled_rule c67666784e286c70d c506505ea77394bb5 c4b6fa92f23c6cc11 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cb904677d16ea298d) (by decide) (by decide)

theorem c4aec2076f77a9946 : Universal (edge c911f88362f5eda35) 18 :=
  LeafCertificates.relabel c911f88362f5eda35 cdb988f8beddd5e25 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c11a0fc987dbad11d) (by decide)

theorem c682e0fa0f8135d96 : Universal (edge c86438e68fcce85d8) 21 :=
  combine_pieces c86438e68fcce85d8 c911f88362f5eda35 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 10 (by exact @c4aec2076f77a9946) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c89278ba748c1e18d : Rule (edge c67666784e286c70d) :=
  labelled_rule c67666784e286c70d c86438e68fcce85d8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c682e0fa0f8135d96) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c41fddac48e832bff : Universal (edge cc9e403fabd418a60) 20 :=
  LeafCertificates.relabel cc9e403fabd418a60 c124b9397d1f11647 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c7c035ef39c253772) (by decide)

def c000f93a4e684c81d : Rule (edge c67666784e286c70d) :=
  labelled_rule c67666784e286c70d cc9e403fabd418a60 c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4)]).get
    20 5 (by exact @c41fddac48e832bff) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cfad8d9b295558ef6 : Universal (edge c67666784e286c70d) 33 :=
  ScoreSeed.by_scores ([c117a7b31701afaca, c89278ba748c1e18d, c000f93a4e684c81d] : List (Rule (edge c67666784e286c70d))).get 33 13 17 (by decide) c41bcc56668f5b260

theorem s28r2t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c67666784e286c70d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cfad8d9b295558ef6) (by decide)

def ca25a250a578acec7 : Rule (edge c0b3775ac9a0867e2) :=
  labelled_rule c0b3775ac9a0867e2 cc9e403fabd418a60 c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5)]).get
    20 6 (by exact @c41fddac48e832bff) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem c59000882393cc777 : Universal (edge c0b3775ac9a0867e2) 35 :=
  ScoreSeed.by_scores ([c1430bb53b1a92037, c21a45963e72391ec, ca25a250a578acec7] : List (Rule (edge c0b3775ac9a0867e2))).get 35 15 19 (by decide) c3402b6a4e94e2c34

theorem s28r3t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 3 0) 35 :=
  SingleCatalog.placed _ c0b3775ac9a0867e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c59000882393cc777) (by decide)

def c9551023540e90cd3 : Rule (edge c23901697193a724b) :=
  labelled_rule c23901697193a724b cc9e403fabd418a60 c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6)]).get
    20 7 (by exact @c41fddac48e832bff) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem ca607339f6c6f1ce4 : Universal (edge c23901697193a724b) 37 :=
  ScoreSeed.by_scores ([c82ad71ae969de373, ce049a3bda3b43301, c9551023540e90cd3] : List (Rule (edge c23901697193a724b))).get 37 17 20 (by decide) c48aea4d5ec4829f9

theorem s28r4t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 4 0) 37 :=
  SingleCatalog.placed _ c23901697193a724b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca607339f6c6f1ce4) (by decide)

theorem c0a6830c21eca7819 : Universal (edge c7c6e421c112d02a6) 17 :=
  combine_pieces c7c6e421c112d02a6 ce2a9b67fe38c8d31 cedc0529d61254e78 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 10]).get
    17 6 (by exact @c87f44193ca8fab8b) (by exact @c7997240998929960) (by decide) (by decide)

def cfe47589240cebfe8 : Rule (edge cea6692591df14c67) :=
  labelled_rule cea6692591df14c67 c506505ea77394bb5 c7c6e421c112d02a6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c0a6830c21eca7819) (by decide) (by decide)

theorem c184ba9ee04c06999 : Universal (edge cea6692591df14c67) 31 :=
  ScoreSeed.by_scores ([cfe47589240cebfe8, cbff729b0ee4304a6] : List (Rule (edge cea6692591df14c67))).get 31 11 16 (by decide) cf3e8a5015196c999

theorem s28r0t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 0 1) 31 :=
  SingleCatalog.placed _ cea6692591df14c67 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c184ba9ee04c06999) (by decide)

theorem c66c4b3557b15dcb3 : Universal (edge c96690de21319d17b) 21 :=
  combine_pieces c96690de21319d17b cdd256377229e1a78 c5c63ba1eb2de8da5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 10 (by exact @c3d1ea07c708a3f3d) (by exact @c1e32f157f15fdd84) (by decide) (by decide)

def c626bc66e05f7bbf4 : Rule (edge c6a8d4e4b2a60319b) :=
  labelled_rule c6a8d4e4b2a60319b c96690de21319d17b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @c66c4b3557b15dcb3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c3d1953a9ecf86e55 : Universal (edge c12ad743e52eb011c) 20 :=
  combine_pieces c12ad743e52eb011c cc9e403fabd418a60 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @c41fddac48e832bff) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c7b7e298899365323 : Rule (edge c6a8d4e4b2a60319b) :=
  labelled_rule c6a8d4e4b2a60319b c12ad743e52eb011c c4038fb9b25c265fd ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3)]).get
    20 4 (by exact @c3d1953a9ecf86e55) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c11cccc6553724614 : Universal (edge c6a8d4e4b2a60319b) 33 :=
  ScoreSeed.by_scores ([ce038769f64fc3c11, c626bc66e05f7bbf4, c7b7e298899365323] : List (Rule (edge c6a8d4e4b2a60319b))).get 33 13 18 (by decide) ca0d9343bd08bf56e

theorem s28r1t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 1 1) 33 :=
  SingleCatalog.placed _ c6a8d4e4b2a60319b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c11cccc6553724614) (by decide)

def cec8044a57c0bf5af : Rule (edge c4925931941876c50) :=
  labelled_rule c4925931941876c50 c12ad743e52eb011c c23c160a343dda29e ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr (.inl 3), .inr (.inl 4)]).get
    20 5 (by exact @c3d1953a9ecf86e55) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem cbaaf3f68b91c5ec9 : Universal (edge c4925931941876c50) 35 :=
  ScoreSeed.by_scores ([cfda484f02804e2c3, c22c0bcea1167a1c8, cec8044a57c0bf5af] : List (Rule (edge c4925931941876c50))).get 35 15 19 (by decide) c0cc74387dcdbfc91

theorem s28r2t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 2 1) 35 :=
  SingleCatalog.placed _ c4925931941876c50 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cbaaf3f68b91c5ec9) (by decide)

theorem ce218a7620d746414 : Universal (edge c9ddf834e9b816dc7) 20 :=
  combine_pieces c9ddf834e9b816dc7 cc9e403fabd418a60 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @c41fddac48e832bff) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cb519a91d036261f9 : Rule (edge c767533bf655ec19e) :=
  labelled_rule c767533bf655ec19e c9ddf834e9b816dc7 c333a878e83ea8d96 ([.inl 0, .inl 1, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 3 (by exact @ce218a7620d746414) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c51003b2811c9772a : Universal (edge c767533bf655ec19e) 33 :=
  ScoreSeed.by_scores ([c18578677a279f846, c5538d2e2b90a10b0, cb519a91d036261f9] : List (Rule (edge c767533bf655ec19e))).get 33 13 18 (by decide) ce04640d12fa5238c

theorem s28r0t2 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false 0 2) 33 :=
  SingleCatalog.placed _ c767533bf655ec19e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c51003b2811c9772a) (by decide)

theorem s28proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 2 false r t)
    (29+2*r+2*t+s28cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce743d932832b32d2) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s28cost r t)
  unfold s28cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s28r0t2 R ht
  exact s28tail r t _ (by omega) (by omega) R ht

noncomputable def s28 : SingleCatalog.Site :=
  ⟨"c16-028623797",ce743d932832b32d2,2,false,s28cost,0,s28cap,fun r t => by exact @s28proved r t⟩

theorem s29tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s29coreCost t≤e) :
    Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge ce743d932832b32d2))) (p:=6) (edge c124b9397d1f11647) {1} 3 ⟨s29labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c124b9397d1f11647) {1} (by exact @c7c035ef39c253772)
    (by omega) (by decide) (fun h => by exact @s29pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s29r0t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 0 0) 29 :=
  SingleCatalog.placed _ ce743d932832b32d2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ca41babdc4dba5323) (by decide)

theorem s29r1t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 1 0) 31 :=
  SingleCatalog.placed _ c56e1aabd65aaae8a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @cc56c8d8a4b86829a) (by decide)

theorem s29r2t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 2 0) 33 :=
  SingleCatalog.placed _ c67666784e286c70d (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cfad8d9b295558ef6) (by decide)

theorem s29r3t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 3 0) 35 :=
  SingleCatalog.placed _ c0b3775ac9a0867e2 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c59000882393cc777) (by decide)

theorem s29r4t0 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 4 0) 37 :=
  SingleCatalog.placed _ c23901697193a724b (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca607339f6c6f1ce4) (by decide)

theorem s29r0t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 0 1) 31 :=
  SingleCatalog.placed _ cea6692591df14c67 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c184ba9ee04c06999) (by decide)

theorem s29r1t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 1 1) 33 :=
  SingleCatalog.placed _ c6a8d4e4b2a60319b (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c11cccc6553724614) (by decide)

theorem s29r2t1 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 2 1) 35 :=
  SingleCatalog.placed _ c4925931941876c50 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cbaaf3f68b91c5ec9) (by decide)

theorem s29r0t2 : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false 0 2) 33 :=
  SingleCatalog.placed _ c767533bf655ec19e (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c51003b2811c9772a) (by decide)

theorem s29proved (r t : ℕ) : Universal (PendantPivot.Growth (edge ce743d932832b32d2) 6 false r t)
    (29+2*r+2*t+s29cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge ce743d932832b32d2) 6 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s29cost r t)
  unfold s29cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s29r0t2 R ht
  exact s29tail r t _ (by omega) (by omega) R ht

noncomputable def s29 : SingleCatalog.Site :=
  ⟨"c16-028623797",ce743d932832b32d2,6,false,s29cost,0,s29cap,fun r t => by exact @s29proved r t⟩

theorem s34pruned (j e : ℕ) (small : 12+j<21) (enough : s34coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cc69edf312c47b698) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7f25a70412818429 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6356e40b9774e7b6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3d714f0133c1f235 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1d98da1290930154) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd935e10664b5cbe6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ccc92db7ba683d8d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce89f01dd01bda8fc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c71221dd906cc391f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac319a865cd4b3fb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c2327bb46bcd33321) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c07004cea76cf85de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c08b675d59b05af3d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2cb8ff2c34435f86 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c91eef965251a0b85) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2ab012814296af5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd8fbcfa4380bbe3e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1031c25fe5f45b4d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce1525551afcee2ee) (by omega)

theorem s34tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s34coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c2145639a844fd97b))) (p:=2) (edge cc69edf312c47b698) {1} 3 ⟨s34labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge cc69edf312c47b698) {1} (by exact @cc147a33b6031e56c)
    (by omega) (by decide) (fun h => by exact @s34pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem c925c0121eb7faa77 : Universal (edge c5c63edbeba5499a8) 19 :=
  combine_pieces c5c63edbeba5499a8 c911f88362f5eda35 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 8 (by exact @c4aec2076f77a9946) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c7dbfe81c0b147cef : Rule (edge c888aed8e1768119a) :=
  labelled_rule c888aed8e1768119a c5c63edbeba5499a8 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c925c0121eb7faa77) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c82a05479b9bde9e0 : Universal (edge c888aed8e1768119a) 33 :=
  ScoreSeed.by_scores ([c7dbfe81c0b147cef, ccb49c641d499bf66] : List (Rule (edge c888aed8e1768119a))).get 33 14 18 (by decide) c8d7f3356d9b5816e

theorem s34r2t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 2 0) 33 :=
  SingleCatalog.placed _ c888aed8e1768119a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c82a05479b9bde9e0) (by decide)

theorem s34r3t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 3 0) 35 :=
  SingleCatalog.placed _ c7e3c5afb8684fa61 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ca3045a3d6c2f0256) (by decide)

theorem c90d726f823995a59 : Universal (edge ce3ecf71c2aac6959) 37 :=
  ScoreSeed.by_scores ([ca06384dbf1d84a4c, cd33d9761300820d2] : List (Rule (edge ce3ecf71c2aac6959))).get 37 16 20 (by decide) c1470e4cdf22bff46

theorem s34r4t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 4 0) 37 :=
  SingleCatalog.placed _ ce3ecf71c2aac6959 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c90d726f823995a59) (by decide)

theorem s34r5t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 5 0) 39 :=
  SingleCatalog.placed _ c41d359ba132bcc9e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c28a1278863257f13) (by decide)

theorem s34r0t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 0 1) 31 :=
  SingleCatalog.placed _ cf8dedcbf1f856e09 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c0f409386401fb84b) (by decide)

theorem c60be1bd6a42b503d : Universal (edge c43f2a918d7aa8b2f) 19 :=
  combine_pieces c43f2a918d7aa8b2f cdd256377229e1a78 c5c9b8f5efd202621 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 9, .inl 10]).get
    18 8 (by exact @c3d1ea07c708a3f3d) (by exact @ca50dab52ff141f32) (by decide) (by decide)

def c05a16b752cf53e50 : Rule (edge ccb79b217b5ab372b) :=
  labelled_rule ccb79b217b5ab372b c43f2a918d7aa8b2f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c60be1bd6a42b503d) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ccf1cc006091b2375 : Universal (edge ccb79b217b5ab372b) 33 :=
  ScoreSeed.by_scores ([c05a16b752cf53e50, c667243c6e50ff194] : List (Rule (edge ccb79b217b5ab372b))).get 33 14 18 (by decide) c6c67171be676aac5

theorem s34r1t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 1 1) 33 :=
  SingleCatalog.placed _ ccb79b217b5ab372b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ccf1cc006091b2375) (by decide)

theorem s34r2t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 2 1) 35 :=
  SingleCatalog.placed _ ce134da8f0739bac8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c3c575d7a5ea76376) (by decide)

theorem c9a50d18d062de31e : Universal (edge c99e69d01289e5170) 37 :=
  ScoreSeed.by_scores ([c6177d226014e9a60, c3f848e89de72fe51] : List (Rule (edge c99e69d01289e5170))).get 37 16 20 (by decide) c8640950db4a76181

theorem s34r3t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false 3 1) 37 :=
  SingleCatalog.placed _ c99e69d01289e5170 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c9a50d18d062de31e) (by decide)

theorem s34proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 2 false r t)
    (29+2*r+2*t+s34cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c2145639a844fd97b) 2 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s34cost r t)
  unfold s34cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s34r1t2 R ht
  exact s34tail r t _ (by omega) (by omega) R ht

noncomputable def s34 : SingleCatalog.Site :=
  ⟨"c16-028625237",c2145639a844fd97b,2,false,s34cost,0,s34cap,fun r t => by exact @s34proved r t⟩

theorem s35pruned (j e : ℕ) (small : 12+j<21) (enough : s35coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cc69edf312c47b698) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7f25a70412818429 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c6356e40b9774e7b6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3d714f0133c1f235 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c1d98da1290930154) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd935e10664b5cbe6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ccc92db7ba683d8d7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce89f01dd01bda8fc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c71221dd906cc391f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac319a865cd4b3fb (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c2327bb46bcd33321) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c07004cea76cf85de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c08b675d59b05af3d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2cb8ff2c34435f86 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c91eef965251a0b85) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca2ab012814296af5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd8fbcfa4380bbe3e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1031c25fe5f45b4d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce1525551afcee2ee) (by omega)

theorem s35tail (r t e : ℕ) (degree : 6≤r+2*t+e) (core : s35coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false r t) (29+2*r+2*t+e) := by
  apply PendantPivot.reversed
  apply PendantPivot.labelled (D:=(rev (edge c2145639a844fd97b))) (p:=6) (edge cc69edf312c47b698) {1} 3 ⟨s35labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=21) (a:=3+r) (extra:=e) (edge cc69edf312c47b698) {1} (by exact @cc147a33b6031e56c)
    (by omega) (by decide) (fun h => by exact @s35pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({1} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s35r2t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 2 0) 33 :=
  SingleCatalog.placed _ c888aed8e1768119a (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c82a05479b9bde9e0) (by decide)

theorem s35r3t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 3 0) 35 :=
  SingleCatalog.placed _ c7e3c5afb8684fa61 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @ca3045a3d6c2f0256) (by decide)

theorem s35r4t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 4 0) 37 :=
  SingleCatalog.placed _ ce3ecf71c2aac6959 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c90d726f823995a59) (by decide)

theorem s35r5t0 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 5 0) 39 :=
  SingleCatalog.placed _ c41d359ba132bcc9e (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c28a1278863257f13) (by decide)

theorem s35r0t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 0 1) 31 :=
  SingleCatalog.placed _ cf8dedcbf1f856e09 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c0f409386401fb84b) (by decide)

theorem s35r1t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 1 1) 33 :=
  SingleCatalog.placed _ ccb79b217b5ab372b (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ccf1cc006091b2375) (by decide)

theorem s35r2t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 2 1) 35 :=
  SingleCatalog.placed _ ce134da8f0739bac8 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c3c575d7a5ea76376) (by decide)

theorem s35r3t1 : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false 3 1) 37 :=
  SingleCatalog.placed _ c99e69d01289e5170 (Sum.elim (Sum.elim ([0, 1, 6, 7, 8, 9, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c9a50d18d062de31e) (by decide)

theorem s35proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c2145639a844fd97b) 6 false r t)
    (29+2*r+2*t+s35cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c2145639a844fd97b) 6 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s35cost r t)
  unfold s35cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r5t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r3t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s35r1t2 R ht
  exact s35tail r t _ (by omega) (by omega) R ht

noncomputable def s35 : SingleCatalog.Site :=
  ⟨"c16-028625237",c2145639a844fd97b,6,false,s35cost,0,s35cap,fun r t => by exact @s35proved r t⟩

theorem cc13c2003fc518537 : Universal (edge c9b6c4a23e45ac84d) 19 :=
  combine_pieces c9b6c4a23e45ac84d c4177c5d458b51faf c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    19 1 (by exact @cf47a1f2ddafd85b2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c0738b4608f812026 : Rule (edge c7e99dc87d9bc6b4c) :=
  labelled_rule c7e99dc87d9bc6b4c c506505ea77394bb5 c9b6c4a23e45ac84d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cc13c2003fc518537) (by decide) (by decide)

theorem ce431e208c43735e6 : Universal (edge c7e99dc87d9bc6b4c) 26 :=
  by_window ([cda183811efd144df, c0738b4608f812026] : List (Rule (edge c7e99dc87d9bc6b4c))).get 26 0 13 (by decide) (by decide)

theorem ca4eb087eafcdb202 : Universal (edge c981caf8a1b34e763) 19 :=
  combine_pieces c981caf8a1b34e763 c4177c5d458b51faf c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    19 2 (by exact @cf47a1f2ddafd85b2) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c645b4b7fa8ca4666 : Rule (edge ce94e32aa1e9ed520) :=
  labelled_rule ce94e32aa1e9ed520 c506505ea77394bb5 c981caf8a1b34e763 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ca4eb087eafcdb202) (by decide) (by decide)

theorem c29510d608be86d52 : Universal (edge ce94e32aa1e9ed520) 28 :=
  by_window ([c02cdb35a8930fce9, c645b4b7fa8ca4666] : List (Rule (edge ce94e32aa1e9ed520))).get 28 0 13 (by decide) (by decide)

theorem c9c492408fd5ddd34 : Universal (edge cdd3ebbc095b1d27b) 19 :=
  combine_pieces cdd3ebbc095b1d27b c4177c5d458b51faf c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    19 3 (by exact @cf47a1f2ddafd85b2) (by exact @c23283b870e88006f) (by decide) (by decide)

def cad3f3f14b2da3731 : Rule (edge c3a92c4a1c5cb68bc) :=
  labelled_rule c3a92c4a1c5cb68bc c506505ea77394bb5 cdd3ebbc095b1d27b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9c492408fd5ddd34) (by decide) (by decide)

theorem c034461f3c7771a0a : Universal (edge c3a92c4a1c5cb68bc) 30 :=
  by_window ([cad3f3f14b2da3731, ccd839a4b630e514e] : List (Rule (edge c3a92c4a1c5cb68bc))).get 30 0 13 (by decide) (by decide)

theorem c8c6ee621f3bc5dc2 : Universal (edge cbb920bf2176ae112) 19 :=
  combine_pieces cbb920bf2176ae112 c4177c5d458b51faf c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    19 4 (by exact @cf47a1f2ddafd85b2) (by exact @cc08c759421f57f75) (by decide) (by decide)

def cec5552031ab5b649 : Rule (edge c0c26fad34954ee2e) :=
  labelled_rule c0c26fad34954ee2e c506505ea77394bb5 cbb920bf2176ae112 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c8c6ee621f3bc5dc2) (by decide) (by decide)

theorem c7a4e7424c34da521 : Universal (edge c0c26fad34954ee2e) 32 :=
  by_window ([cec5552031ab5b649, c22080779d6557936] : List (Rule (edge c0c26fad34954ee2e))).get 32 0 13 (by decide) (by decide)

theorem c51ec4520d6baee97 : Universal (edge c9dde1612bae08f3e) 19 :=
  combine_pieces c9dde1612bae08f3e c4177c5d458b51faf c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    19 5 (by exact @cf47a1f2ddafd85b2) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def c5d95116311b14b52 : Rule (edge cf48f06565988d5b6) :=
  labelled_rule cf48f06565988d5b6 c506505ea77394bb5 c9dde1612bae08f3e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c51ec4520d6baee97) (by decide) (by decide)

theorem c7d452a2073f5ca7e : Universal (edge cf48f06565988d5b6) 34 :=
  by_window ([c5d95116311b14b52, c5875feeef3819c86] : List (Rule (edge cf48f06565988d5b6))).get 34 0 13 (by decide) (by decide)

theorem c1ea0685e47dec074 : Universal (edge c80edd4f5702c9169) 19 :=
  combine_pieces c80edd4f5702c9169 c4177c5d458b51faf c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    19 6 (by exact @cf47a1f2ddafd85b2) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def c530b495394ef1bfd : Rule (edge c6b4ff237659527a5) :=
  labelled_rule c6b4ff237659527a5 c506505ea77394bb5 c80edd4f5702c9169 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c1ea0685e47dec074) (by decide) (by decide)

theorem c6f1aa387a6a759a7 : Universal (edge c6b4ff237659527a5) 36 :=
  by_window ([c530b495394ef1bfd, ca2e75259f24825d0] : List (Rule (edge c6b4ff237659527a5))).get 36 0 13 (by decide) (by decide)

theorem s79pruned (j e : ℕ) (small : 12+j<19) (enough : s79coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4177c5d458b51faf) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cec9ed51f0518e561 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c16410f5a3923edc7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7e99dc87d9bc6b4c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ce431e208c43735e6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce94e32aa1e9ed520 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c29510d608be86d52) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3a92c4a1c5cb68bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c034461f3c7771a0a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0c26fad34954ee2e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c7a4e7424c34da521) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf48f06565988d5b6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c7d452a2073f5ca7e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6b4ff237659527a5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6f1aa387a6a759a7) (by omega)

theorem s79tail (r t e : ℕ) (degree : 4≤r+2*t+e) (core : s79coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c16fb9ab4540feee8)) (p:=9) (edge c4177c5d458b51faf) {0} 3 ⟨s79labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=19) (a:=3+r) (extra:=e) (edge c4177c5d458b51faf) {0} (by exact @cf47a1f2ddafd85b2)
    (by omega) (by decide) (fun h => by exact @s79pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem cdea1d23795dc4667 : Universal (edge c9103ff74a9aef38d) 21 :=
  by_window ([cc98936579c283e06, c3c65732cefc2c919, cb499e5c088fc14af] : List (Rule (edge c9103ff74a9aef38d))).get 21 0 10 (by decide) (by decide)

def cfa66f1dac3b6cca2 : Rule (edge c0e6923febfdf55a8) :=
  labelled_rule c0e6923febfdf55a8 c506505ea77394bb5 c9103ff74a9aef38d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @cdea1d23795dc4667) (by decide) (by decide)

def c2f2d850204b240e8 : Rule (edge c0e6923febfdf55a8) :=
  labelled_rule c0e6923febfdf55a8 c318e866e782d32cc c4177c5d458b51faf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 19 (by exact @cdc2b1b079392c4a9) (by exact @cf47a1f2ddafd85b2) (by decide) (by decide)

theorem cd262f9cd4b699863 : Universal (edge c0e6923febfdf55a8) 24 :=
  by_window ([c26ec6ca56b4f6462, cfa66f1dac3b6cca2, c63ea77bdf1e32141, c2f2d850204b240e8] : List (Rule (edge c0e6923febfdf55a8))).get 24 0 12 (by decide) (by decide)

def c155c9d67c836c76e : Rule (edge c16fb9ab4540feee8) :=
  labelled_rule c16fb9ab4540feee8 c506505ea77394bb5 c0e6923febfdf55a8 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cd262f9cd4b699863) (by decide) (by decide)

def c5c977aad52dc2ba8 : Rule (edge c16fb9ab4540feee8) :=
  labelled_rule c16fb9ab4540feee8 c333a878e83ea8d96 c4177c5d458b51faf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @cf47a1f2ddafd85b2) (by decide) (by decide)

theorem c0542d7d1f6b8b7d5 : Universal (edge c16fb9ab4540feee8) 29 :=
  by_window ([c0e9aa9bc42ae1ad3, c155c9d67c836c76e, c5c977aad52dc2ba8] : List (Rule (edge c16fb9ab4540feee8))).get 29 0 13 (by decide) (by decide)

theorem s79r0t0 : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true 0 0) 29 :=
  SingleCatalog.placed _ c16fb9ab4540feee8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0542d7d1f6b8b7d5) (by decide)

def c64000d5e3dad60ff : Rule (edge c4fad85c96f687aba) :=
  labelled_rule c4fad85c96f687aba c4038fb9b25c265fd c4177c5d458b51faf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 3]).get
    4 19 (by exact @cc08c759421f57f75) (by exact @cf47a1f2ddafd85b2) (by decide) (by decide)

def cbc3acf6def576b9d : Rule (edge c8e752f861ffc8369) :=
  labelled_rule c8e752f861ffc8369 c333a878e83ea8d96 c4177c5d458b51faf ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inl 2]).get
    3 19 (by exact @c23283b870e88006f) (by exact @cf47a1f2ddafd85b2) (by decide) (by decide)

theorem cc7f9e21f8366a94e : Universal (edge cc6fc0c21f24d87c9) 24 :=
  LeafCertificates.relabel cc6fc0c21f24d87c9 c0e6923febfdf55a8 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 11]).get false (by decide) (by decide) (by exact @cd262f9cd4b699863) (by decide)

def c01a75cbf5dbf35ac : Rule (edge c8e752f861ffc8369) :=
  labelled_rule c8e752f861ffc8369 c506505ea77394bb5 cc6fc0c21f24d87c9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @cc7f9e21f8366a94e) (by decide) (by decide)

theorem c7dcefac11a7a9722 : Universal (edge c8e752f861ffc8369) 27 :=
  by_window ([c7fe1d0d862707397, cbc3acf6def576b9d, c01a75cbf5dbf35ac] : List (Rule (edge c8e752f861ffc8369))).get 27 0 13 (by decide) (by decide)

def c3cae865494196bb3 : Rule (edge c4fad85c96f687aba) :=
  labelled_rule c4fad85c96f687aba c506505ea77394bb5 c8e752f861ffc8369 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c7dcefac11a7a9722) (by decide) (by decide)

theorem c193a4bcc5e5e33d3 : Universal (edge c4fad85c96f687aba) 31 :=
  by_window ([ce2b5968a79da6cc2, c64000d5e3dad60ff, c3cae865494196bb3] : List (Rule (edge c4fad85c96f687aba))).get 31 0 13 (by decide) (by decide)

theorem s79r1t0 : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true 1 0) 31 :=
  SingleCatalog.placed _ c4fad85c96f687aba (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c193a4bcc5e5e33d3) (by decide)

def cd471cd8d189098fc : Rule (edge cc08c703c105f1532) :=
  labelled_rule cc08c703c105f1532 c333a878e83ea8d96 c9b6c4a23e45ac84d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @cc13c2003fc518537) (by decide) (by decide)

theorem c652bb24d42dc21ec : Universal (edge cc08c703c105f1532) 31 :=
  by_window ([c3cfe6e7ab1bd74db, cd471cd8d189098fc] : List (Rule (edge cc08c703c105f1532))).get 31 3 13 (by decide) (by decide)

theorem s79r0t1 : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true 0 1) 31 :=
  SingleCatalog.placed _ cc08c703c105f1532 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c652bb24d42dc21ec) (by decide)

def c6716f1dcf7b43587 : Rule (edge c6c87263462ae6b2f) :=
  labelled_rule c6c87263462ae6b2f c4038fb9b25c265fd c9b6c4a23e45ac84d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inl 3]).get
    4 19 (by exact @cc08c759421f57f75) (by exact @cc13c2003fc518537) (by decide) (by decide)

theorem c473f624c3d6d9659 : Universal (edge c6c87263462ae6b2f) 33 :=
  by_window ([cacb73421fa6b9ff9, c6716f1dcf7b43587] : List (Rule (edge c6c87263462ae6b2f))).get 33 4 13 (by decide) (by decide)

theorem s79r1t1 : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c6c87263462ae6b2f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c473f624c3d6d9659) (by decide)

theorem s79proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true r t)
    (29+2*r+2*t+s79cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c16fb9ab4540feee8) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s79cost r t)
  unfold s79cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s79r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s79r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s79r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s79r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s79r1t1 R ht
  exact s79tail r t _ (by omega) (by omega) R ht

noncomputable def s79 : SingleCatalog.Site :=
  ⟨"c16-224002114",c16fb9ab4540feee8,9,true,s79cost,1,s79cap,fun r t => by exact @s79proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

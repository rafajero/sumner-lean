import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x06
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x09
import Sumner_SingleLayer00x10
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x07
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x02
import Sumner_SingleLayer03x03
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x03
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x05
import Sumner_SingleLayer04x06
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
import Sumner_SingleLayer05x02
import Sumner_SingleLayer05x03

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def c902e04839edc6d6c : Rule (edge ccbd46e6f04f1f00e) :=
  labelled_rule ccbd46e6f04f1f00e c6908af8c87dfe9b6 cd87bd5ec55487cf9 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 18 (by exact @cad6b16d14ebaaee9) (by exact @c8dcc49e1d01c66fd) (by decide) (by decide)

theorem c547f3dd5376a7f87 : Universal (edge cc091b0f0f4f4b4af) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc091b0f0f4f4b4af))).get ([ccf65fbcbd4cfd043, c88e284d6aba21017] : List (PortOrder.Rule (edge cc091b0f0f4f4b4af))).get 40 20 (by decide) (by decide) (by decide)

theorem s57r0t1 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 0 1) 31 :=
  SingleCatalog.placed _ cad1cd24c4eaf19d3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c48dd886bb2fe9560) (by decide)

theorem s57r1t1 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 1 1) 33 :=
  SingleCatalog.placed _ cff5b110e03b4307d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c0f7ca3dd5a2bba9c) (by decide)

theorem s57r2t1 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c06316959e3183c12 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c839d8dc9dabcb4ab) (by decide)

theorem s57r3t1 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 3 1) 37 :=
  SingleCatalog.placed _ ca797f91f5dde8873 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cd8d94fadb0b97e88) (by decide)

noncomputable def cf1a2eef2fe593f91 : PortOrder.Rule (edge ca8b370caa6ac1dab) :=
  PortOrder.labelled ca8b370caa6ac1dab (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c0fbfa6560d370da3 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c0fbfa6560d370da3 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @caee72bb9e12aa121) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ca8b370caa6ac1dab.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c0fbfa6560d370da3 c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s57r0t2 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 0 2) 33 :=
  SingleCatalog.placed _ c3dd1efff5fad3f70 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cdcfacb804688e9e5) (by decide)

theorem s57r1t2 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c078f738f6419887d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c96389bf43409f155) (by decide)

theorem s57r2t2 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c413183df2eea36e7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c93ed39c36f139603) (by decide)

theorem s57r0t3 : Universal (PendantPivot.Growth (edge c571468d4bae938cb) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c6157d365fe93c040 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c4f567efeb6d5c54f) (by decide)

def c5c3b61bc4e45ee89 : Rule (edge c5f980b2a79ddcff0) :=
  labelled_rule c5f980b2a79ddcff0 c506505ea77394bb5 cc6f16364fd6d9a2e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c8c7a6d2f4121e55c) (by decide) (by decide)

theorem s58pruned (j e : ℕ) (small : 12+j<22) (enough : s58coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c5f980b2a79ddcff0) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c780821467a23ba85 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c4895046238683ac7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c26b191bd8c4535d9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb8c21770f39f88ec) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c54df25469ef83610 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c6db26fd063989667) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c597e657dea76ce78 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cf20e76afe86fc944) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce14d154347264dba (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c971609fbc15d17f3) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c906f874c34468876 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cb59674c2e0cade4b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0691ba392f0f52ee (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6ac752ee4a278abc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8d40f128c2634b5f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c562c61962573bbe9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c386dd3f2117760cf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c7cb3f5bccc954140) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c47871a5155fa272c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cccccd5054d03d1cc) (by omega)

def c6dd0e885cb399d25 : Rule (edge c9c8008e588f0271f) :=
  labelled_rule c9c8008e588f0271f c8f734249acbbb1cd c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c57547b2f3aaf0a47) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c819b5c2e3008af8a : Rule (edge c59d2306a7aac9b25) :=
  labelled_rule c59d2306a7aac9b25 c506505ea77394bb5 cac88afc127ecfbf2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c5fd129329e561cc5) (by decide) (by decide)

def cdb5d75d320ed5178 : Rule (edge cb4783e5b954299e2) :=
  labelled_rule cb4783e5b954299e2 c506505ea77394bb5 ce8d1839195ca9126 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cd4ae2465ba7d756f) (by decide) (by decide)

theorem ca5aaad5fef0cad89 : Universal (edge c1f1934c017ea34be) 18 :=
  by_window ([c4d1a8e79de78c298, cd164b42642f16516, c2fd5b5da44999055] : List (Rule (edge c1f1934c017ea34be))).get 18 0 8 (by decide) (by decide)

theorem c31abf7a7a6bfd952 : Universal (edge c63549862b04a84e7) 28 :=
  ScoreSeed.by_scores ([c9a9efcc47e6d2e47, c91086f3a0799816e, ca1b86ab1d9e2dfb8] : List (Rule (edge c63549862b04a84e7))).get 28 13 15 (by decide) (PortOrder.turn_middle (D:=edge c63549862b04a84e7) (E:=edge c9abba6be6aa075e5) (by decide) c1665c19776a5d1a5 (by decide))

theorem s58r5t0 : Universal (PendantPivot.Growth (edge c9c8008e588f0271f) 12 true 5 0) 40 :=
  SingleCatalog.placed _ cd4b962b6f06595e2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ce0121d1943d436e4) (by decide)

def c13c0795ca2e49c15 : Rule (edge cf51f025251fadd03) :=
  labelled_rule cf51f025251fadd03 c506505ea77394bb5 c1308f99da52c36a1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cca223a3c6e64840b) (by decide) (by decide)

def cb3b932ee236680c1 : Rule (edge c7e9e9dd0d287ec27) :=
  labelled_rule c7e9e9dd0d287ec27 c506505ea77394bb5 cb1309582d1172f0f ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c47d418e2f78a8ad2) (by decide) (by decide)

def ca261cc022c961767 : Rule (edge c095b3da1ddd2ed90) :=
  labelled_rule c095b3da1ddd2ed90 c506505ea77394bb5 c03cb3213088f303f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c53cb66b4018811b4) (by decide) (by decide)

def c52b7a57f4b376661 : Rule (edge c35321d3db38d619a) :=
  labelled_rule c35321d3db38d619a c506505ea77394bb5 c0c1afed5bdb45456 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cffa7ca22032ce3de) (by decide) (by decide)

theorem c5440f6e5f77f8c07 : Universal (edge c329989b43e61ca39) 18 :=
  combine_pieces c329989b43e61ca39 cd6f178b0e40f5373 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr 0, .inr 1, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @c2e84b8b4c15ec094) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c64a411f0eb5654a9 : Rule (edge c1da82d3c792a8727) :=
  labelled_rule c1da82d3c792a8727 c6908af8c87dfe9b6 cb0f061ef26490b32 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @cad6b16d14ebaaee9) (by exact @c4683afd14ecf223c) (by decide) (by decide)

def c83187c7771b3fff5 : Rule (edge cc46ee775aa8b1e39) :=
  labelled_rule cc46ee775aa8b1e39 c506505ea77394bb5 c39ce3384a389a67b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cba6c815c4ac4f098) (by decide) (by decide)

def c437f10579595ed68 : Rule (edge cc46ee775aa8b1e39) :=
  labelled_rule cc46ee775aa8b1e39 c23c160a343dda29e ce7f8b9317568b35a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inl 3, .inl 4]).get
    5 16 (by exact @c3eac7d81e22cfc6b) (by exact @ccfa0047cee7ba7d5) (by decide) (by decide)

theorem c08748bbd80058c8a : Universal (edge ce69e3c8c343e57c3) 17 :=
  combine_pieces ce69e3c8c343e57c3 c5806b6cdb00745f1 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @cab73974c4147e596) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def c3f42f472a3401cce : Rule (edge c396befb880403e3f) :=
  labelled_rule c396befb880403e3f c506505ea77394bb5 c9bf8f77a3e1fb585 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8e87d40b065381d5) (by decide) (by decide)

def c9c83ca48bccc2ae7 : Rule (edge c396befb880403e3f) :=
  labelled_rule c396befb880403e3f c4038fb9b25c265fd cf7ad2e7df76d851c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inl 3]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @ca198b8e807952c3a) (by decide) (by decide)

def c5777f747a1fa8737 : Rule (edge c3a01ae4666f92916) :=
  labelled_rule c3a01ae4666f92916 c333a878e83ea8d96 cb0ba0a4da4ca6260 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c1e343bab096b98bd) (by decide) (by decide)

def c1f442cface9016df : Rule (edge c36fbcc6073ab32a0) :=
  labelled_rule c36fbcc6073ab32a0 c506505ea77394bb5 cf0e9fb62e807a149 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c36501fccec0a3c49) (by decide) (by decide)

theorem c6ba067a90a0a85a0 : Universal (edge c8842a89c803bf035) 12 :=
  combine_pieces c8842a89c803bf035 c8cdac47cc4e5eb49 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c319f561de5aa439c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem s59pruned (j e : ℕ) (small : 12+j<22) (enough : s59coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c1506fa25ce83e12d) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce52479dcfc03f90c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c87e121134691448f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc5147e45f0c213a6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb5f32e166b63f324) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4c369430097f44ef (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c16c3dc7e05777df6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2a2ffa862aea7601 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c7185f75e360a649e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c84c7cb135c708918 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c62644056fa1da9d8) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c86bfc3ed26eb7a3e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c6b2cd11f47895cbd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c49ff0b42b1625909 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @ca9f472687002ff3c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf63568bdeb8e6784 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cfe3be5069ffcf94e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5978c1f8f9a46179 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c8f7e0a025e0bff76) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c187a259800ffd488 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cba2d6e2b824d27c2) (by omega)

def cb71c9239b0796ff7 : Rule (edge c33015439cdc035d6) :=
  labelled_rule c33015439cdc035d6 c2ebaa909fcaabdd3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c4b9282b9b9e4b7c3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4eddf76524984745 : Rule (edge c0b26b12677e77dd0) :=
  labelled_rule c0b26b12677e77dd0 c333a878e83ea8d96 c8cdac47cc4e5eb49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c319f561de5aa439c) (by decide) (by decide)

theorem cdcc99732b705a0e0 : Universal (edge cb10dd8336e621517) 16 :=
  combine_pieces cb10dd8336e621517 c7ce723727a6da5ac c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    16 2 (by exact @ca1552a9d6cb6dc29) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cc06f1dcfbbc56ea0 : Rule (edge ce8ee1637d74c74bf) :=
  labelled_rule ce8ee1637d74c74bf c506505ea77394bb5 c505d8983b6d8b4f7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @cade92b2a637323b3) (by decide) (by decide)

def c2aadc8565e972b61 : Rule (edge c818acbd635722e9c) :=
  labelled_rule c818acbd635722e9c c4038fb9b25c265fd c8cdac47cc4e5eb49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c319f561de5aa439c) (by decide) (by decide)

def ce0677964f59e7645 : Rule (edge ce98c9f71cdaec008) :=
  labelled_rule ce98c9f71cdaec008 c23c160a343dda29e c8cdac47cc4e5eb49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c319f561de5aa439c) (by decide) (by decide)

theorem c6a38b1f2d13b7d44 : Universal (edge c7c1b32015da8bc60) 19 :=
  combine_pieces c7c1b32015da8bc60 c6f55f32aff069fa4 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @caf6d48267321d63b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c0f4a9e05dc79f0f0 : Rule (edge c13fba1681a8281fe) :=
  labelled_rule c13fba1681a8281fe c610b7f39ce6e06a1 c8cdac47cc4e5eb49 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5]).get
    6 12 (by exact @c3ce7e2d578d5b7e1) (by exact @c319f561de5aa439c) (by decide) (by decide)

def c805ebdd894fda576 : Rule (edge c13fba1681a8281fe) :=
  labelled_rule c13fba1681a8281fe c506505ea77394bb5 c7fd4d11aa2f69140 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c61a226f692faf715) (by decide) (by decide)

theorem c77edf5a39bfa3d22 : Universal (edge c857cb926cca15804) 38 :=
  SingleCatalog.equal_score ([c87fb8c2a77637d1e] : List (Rule (edge c857cb926cca15804))).get cc8987b14368cbf7c 19 true (by decide) (by decide) (by decide)

theorem c72927182e120cb00 : Universal (edge c2c259186e4a12b08) 40 :=
  SingleCatalog.equal_score ([ce21f5293e6967c17] : List (Rule (edge c2c259186e4a12b08))).get ca1faba367446f6f9 20 true (by decide) (by decide) (by decide)

theorem cd802898993795722 : Universal (edge ce493f5b65ae6ef5d) 12 :=
  combine_pieces ce493f5b65ae6ef5d c8cdac47cc4e5eb49 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0]).get
    12 1 (by exact @c319f561de5aa439c) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cd0c98812c08ccb3a : Universal (edge cfad0b32d153015d7) 16 :=
  by_window ([cc41fe9c41518428e, cc3ef7390bc580ffb] : List (Rule (edge cfad0b32d153015d7))).get 16 0 8 (by decide) (by decide)

def c9534a78ae74206eb : Rule (edge c74980c6c5e72395b) :=
  labelled_rule c74980c6c5e72395b c506505ea77394bb5 cd788cbd613ed6a54 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @cb09c95d74feb5699) (by decide) (by decide)

def c763f6bea64e32bea : Rule (edge c74980c6c5e72395b) :=
  labelled_rule c74980c6c5e72395b c333a878e83ea8d96 c39dabd682956e400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @c2296ae1cb94870c4) (by decide) (by decide)

theorem cec5b2c1e2b250f1c : Universal (edge cdd919a932ff5f2e6) 17 :=
  combine_pieces cdd919a932ff5f2e6 c7f0d9d41034f0264 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @cd418421067d03a3d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c78b3bad4df330d79 : Rule (edge cd0863b6e06ca0d03) :=
  labelled_rule cd0863b6e06ca0d03 c4038fb9b25c265fd c39dabd682956e400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c2296ae1cb94870c4) (by decide) (by decide)

theorem cda688529b0455804 : Universal (edge c9c53db6227106d60) 20 :=
  combine_pieces c9c53db6227106d60 c83b7d2ef011c58c9 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c2bf5d3d073625389) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c698d22559a5f33f6 : Rule (edge c2f64fb9866d9ceb9) :=
  labelled_rule c2f64fb9866d9ceb9 c23c160a343dda29e c39dabd682956e400 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 8), .inl 3, .inl 4]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c2296ae1cb94870c4) (by decide) (by decide)

def ce891ca958100c0f2 : Rule (edge c2f64fb9866d9ceb9) :=
  labelled_rule c2f64fb9866d9ceb9 c506505ea77394bb5 c1b980e2bb628b7e6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7c2dd3f61c0fb0cb) (by decide) (by decide)

theorem c66e814a768393714 : Universal (edge c7830f5e0d1378aad) 38 :=
  SingleCatalog.equal_score ([c060c024d86a23a9b] : List (Rule (edge c7830f5e0d1378aad))).get c3fc5af4ef8bbd20f 19 true (by decide) (by decide) (by decide)

theorem c11ec9d8d294a4c1d : Universal (edge c015878b8ca48bf95) 17 :=
  combine_pieces c015878b8ca48bf95 cd2361e3a8679521f c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @c9461db3163c80573) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem ce11f8f2efaf507fd : Universal (edge cb4130642034b2f0f) 20 :=
  combine_pieces cb4130642034b2f0f c052a29ac1a5d3e1f c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c6aff3153176b89ee) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c110d0d152ad77561 : Universal (edge c0bd5df2611a845b2) 12 :=
  combine_pieces c0bd5df2611a845b2 c8cdac47cc4e5eb49 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inr 2]).get
    12 3 (by exact @c319f561de5aa439c) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c6c45ba1c0c49593f : Universal (edge cfd88a044103c0d8e) 18 :=
  by_window ([ce9498b7ec3dd09ba, c4f04b22c91b10b20, c0a34696cd20178d8] : List (Rule (edge cfd88a044103c0d8e))).get 18 0 8 (by decide) (by decide)

theorem s60pruned (j e : ℕ) (small : 12+j<22) (enough : s60coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0c0bdf5b0ff89431) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc729fcb190d571fc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ccdbf6262d0e56431) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cce5ed9f6e98f6257 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c953be138439a3519) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c173ca9b6b1d7dd9f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c0bc08842864355ce) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce42011e9f9e7f2cc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c6a3e1a8764061413) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb2b67d78d2e447de (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c5e044f5bfc14d112) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3fe4d34945c0676c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c308d4692e0174547) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdd0d1a567a261d5c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cb3d49482d1e939ce) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc70ba97c5404b7ce (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cee967049b59a4888) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbd7c14cdbb766ef4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c771d538b5ddb4528) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c89fc9544e61f9f36 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c5f35a2394f65e807) (by omega)

theorem s60r1t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 1 0) 32 :=
  SingleCatalog.placed _ c77fe58373080b69a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c273118a42dd8ae7d) (by decide)

def c73229b526ee073c6 : Rule (edge c351dbf15eb2370a5) :=
  labelled_rule c351dbf15eb2370a5 c35a0d103dd7367fb c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cd2bcdff0488b45d4) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cbfaf8a05951cc262 : Universal (edge c14744918a1aa22a1) 24 :=
  ScoreSeed.by_scores ([ce2dee3b0b8ba5f87, c96b6101e236de7b3, c60ca2f0317f7f19d] : List (Rule (edge c14744918a1aa22a1))).get 24 10 13 (by decide) (PortOrder.turn_middle (D:=edge c14744918a1aa22a1) (E:=edge cadbe14d97df782b0) (by decide) cf48e09c87b8cbf43 (by decide))

def c1120417c7bda8833 : Rule (edge c9f9a5f511a90b8ae) :=
  labelled_rule c9f9a5f511a90b8ae c084ff2ae8f7c7cd1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cc0a9404349cb0c1b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cff3d5d883a670d8b : Universal (edge c138fb6c82ec67adf) 26 :=
  ScoreSeed.by_scores ([c9d88b4a7c8de5f3d, c99cf5a671e16bc70, c28d6323b5851ed77] : List (Rule (edge c138fb6c82ec67adf))).get 26 11 13 (by decide) (PortOrder.turn_middle (D:=edge c138fb6c82ec67adf) (E:=edge c535bb7b94bd2f8df) (by decide) ca7329cb19290541d (by decide))

def c9067b905fce65812 : Rule (edge c7c15d4f70dcd273a) :=
  labelled_rule c7c15d4f70dcd273a c606d49220851fba1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c553c9da851d1970b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4124b955b86e2943 : Rule (edge cbaf53b68b1c15915) :=
  labelled_rule cbaf53b68b1c15915 c506505ea77394bb5 c34a15cb9172a2857 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8a53e640db751843) (by decide) (by decide)

theorem s60r5t0 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 5 0) 40 :=
  SingleCatalog.placed _ c8461588ef5e3c96d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c6a66d321d774adae) (by decide)

theorem s60r0t1 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c5ac40efc03c708f8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c73c115c1bfeceabb) (by decide)

theorem s60r1t1 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c1267e58499b0f923 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cc3c68cc031bdaecb) (by decide)

theorem s60r2t1 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c03dea87f1f3d0fb4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c5c19149e873ecc27) (by decide)

theorem s60r3t1 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 3 1) 37 :=
  SingleCatalog.placed _ c1cebde865828a02f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cf7e36f1ceceb17ef) (by decide)

noncomputable def cee0c575a031fb2b4 : PortOrder.Rule (edge c81be4dd09b65fd63) :=
  PortOrder.labelled c81be4dd09b65fd63 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce7bc0d58a21ec28e c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce7bc0d58a21ec28e c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c44d9e2dc28193805) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c81be4dd09b65fd63.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce7bc0d58a21ec28e c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s60r0t2 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c58cc98b82e274262 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c477291f981f964e3) (by decide)

theorem s60r1t2 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 1 2) 35 :=
  SingleCatalog.placed _ caaea87f183780c0a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cd1b26bf2bc067524) (by decide)

theorem s60r2t2 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 2 2) 37 :=
  SingleCatalog.placed _ cc1b0d4df42ac41c5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c2ad895d4a323ed99) (by decide)

theorem s60r0t3 : Universal (PendantPivot.Growth (edge c4f2e55b7a784c25f) 9 true 0 3) 35 :=
  SingleCatalog.placed _ c6b85b904fd4cbcf6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c55d6fee4d8e05d4e) (by decide)

theorem s61pruned (j e : ℕ) (small : 12+j<22) (enough : s61coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c3327957577f5c7a5) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbce3ef89b4bfbb32 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c8608edeb561a10a7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c006ccae94c73a2f8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c98260c72e9b7ad2c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb62b9c000b7943bf (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c48156c0c9777c5a9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c326c90554012d04c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c1bcc4529e207c829) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c228a1f41f00e0708 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c0f28002ee66c74fa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41d25b2f3c2c37b4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c1940664e520ab65f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca5523d9e5f639853 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c1ed6d022e634982c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceda3daa58542b8b0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c78cc6aec3b56dada) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cae8e771e8ae879b5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c43aea8d7a746132d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cfb422857d0647108 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c27e177822f435cfd) (by omega)

theorem c8c617d8b44cc7a71 : Universal (edge c66c1f8088f890a49) 15 :=
  combine_pieces c66c1f8088f890a49 c349405e86a050fcc ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 4 (by exact @ca89de2e119d16f00) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

theorem cb381c7a0d849c6aa : Universal (edge c85478ff9a6de2c15) 17 :=
  combine_pieces c85478ff9a6de2c15 cea625ee6940a3e86 ca62d18ca48b3dfa8 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    17 4 (by exact @c19b56654a7d06d2d) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def caf6f6fc6e21f9463 : Rule (edge c970ad9d0ec5ad57c) :=
  labelled_rule c970ad9d0ec5ad57c c8c9166f37811c2b6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c1567393ccd7f091a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc02c71e07ea57fde : Rule (edge c4aa233db3d24cd65) :=
  labelled_rule c4aa233db3d24cd65 c506505ea77394bb5 cdb3a4cd5b790cede ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c92e338254341c184) (by decide) (by decide)

theorem s61r0t1 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 0 1) 31 :=
  SingleCatalog.placed _ cd34f28332f4022aa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c6e5f9ec8c0461998) (by decide)

theorem s61r1t1 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c0c68608fe457f9b7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c788b37f21491a7ef) (by decide)

theorem s61r2t1 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 2 1) 35 :=
  SingleCatalog.placed _ cb0b620a5f2dacb05 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c72b4fb892e151480) (by decide)

theorem s61r3t1 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 3 1) 37 :=
  SingleCatalog.placed _ cb964ee2646323029 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c53aba19463a5183e) (by decide)

noncomputable def ca7fb9f16baf5d68c : PortOrder.Rule (edge c18f68466195f68ba) :=
  PortOrder.labelled c18f68466195f68ba (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c056e08d78837f52c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 c056e08d78837f52c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @cc0d2e2a21d914a90) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c18f68466195f68ba.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 c056e08d78837f52c c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s61r0t2 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c006bbd549b10d597 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @cc1beffb3c43410f2) (by decide)

theorem s61r1t2 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c905895430faa5749 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c039fc22841752af1) (by decide)

theorem s61r2t2 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 2 2) 37 :=
  SingleCatalog.placed _ cd04135f593a57edf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c94f1efaa65612a63) (by decide)

theorem s61r0t3 : Universal (PendantPivot.Growth (edge c25aba550ec47c7db) 9 true 0 3) 35 :=
  SingleCatalog.placed _ c3cb1bb0189edddbf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c32b29886125afea5) (by decide)

theorem s62pruned (j e : ℕ) (small : 12+j<22) (enough : s62coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c0d58b0047afa316c) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4dcf4e063083d80b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c89239be12a8eff7b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6eb20a9c62d1bfdc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c68f0e0dc92117516) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2c10978faeb0fde7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @c2c5919febb207058) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8d288f18fc75a239 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @cdd6b1a44f2a48a17) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c660814aa96058a57 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c6728d0089f04db95) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc7582c96596174ec (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c839d37e03e3efd09) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1624ac53aa11bef6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6d4a3d3a07fdc9df) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cac7d4c5a1ce6e01a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c2f1bfc73d1eb1bd0) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdbb2da1f7fac41d0 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c14c091932cffb094) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2952417a2e2b9cc3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c1f484eb0a1b4782e) (by omega)

def ce8433bb3f8a9f474 : Rule (edge ceb3c105be85a9db3) :=
  labelled_rule ceb3c105be85a9db3 c67c13ef5ef4bf4e1 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @ca4cfe48df739f7bd) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cdf6112663420e2e2 : Rule (edge c25d1303d4d8e8fea) :=
  labelled_rule c25d1303d4d8e8fea cd0b0d133371e4c04 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c28473b2a0558a637) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca534952ea68cec6c : Rule (edge c6d22045f0fb2d881) :=
  labelled_rule c6d22045f0fb2d881 cb399fba45f2e6cb4 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c505091c3c64f46c6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c42de7ee12a8a8170 : Universal (edge ce3b207055d6045f0) 24 :=
  by_window ([c928bf9517570110c, cf6070b795f634e87] : List (Rule (edge ce3b207055d6045f0))).get 24 0 12 (by decide) (by decide)

def cc8bff9ea3c8e51af : Rule (edge c68a112f383ec1ee3) :=
  labelled_rule c68a112f383ec1ee3 cd6eed4f050360ef6 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cb22b2485551d7116) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cdaeb21705587cf40 : Universal (edge c4412e8b2591babeb) 24 :=
  by_window ([c9208053fa9e043ac, c0df007441f81a5b4, cef60d2eed37a467a] : List (Rule (edge c4412e8b2591babeb))).get 24 0 12 (by decide) (by decide)

def c0a52c8829ddf3274 : Rule (edge cf1a80b391e4d7c5d) :=
  labelled_rule cf1a80b391e4d7c5d cb138bcef6e2dc791 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cb3df3b721fa45b72) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c29d05cb6ce0433a1 : Universal (edge cc8d4001fa084bfa3) 21 :=
  combine_pieces cc8d4001fa084bfa3 c2a294b09280f5d0a c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 2 (by exact @c5e3fc3792b36a4f1) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem s62r5t0 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 5 0) 40 :=
  SingleCatalog.placed _ cceec4d0c50bac40b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cd306faf8fecd7e58) (by decide)

theorem s62r0t1 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 0 1) 31 :=
  SingleCatalog.placed _ c490d658f358fd04d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c7a2eab6c19f92db3) (by decide)

theorem s62r1t1 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c4f5b270ac6705261 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c2709007672b5c923) (by decide)

theorem s62r2t1 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 2 1) 35 :=
  SingleCatalog.placed _ ce0a4aee7a71ddaff (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c7da0ab7f8c865ea1) (by decide)

theorem s62r3t1 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 3 1) 37 :=
  SingleCatalog.placed _ cc0088e7292f8041c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @ce5149abb4bd5cb36) (by decide)

noncomputable def c80f535e3a60d8e33 : PortOrder.Rule (edge c05e19a91bd62e826) :=
  PortOrder.labelled c05e19a91bd62e826 (PortOrder.four 0 3 16 0) (PortOrder.four 0 4 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce61425dae8331eef c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 ca62d18ca48b3dfa8 ce61425dae8331eef c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c0438b30a0b68fe7b) (by exact @c1cb042cfd61bf7e9) (by exact @c7227043c9b76d235))
    cae661a1d79fbf701 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c05e19a91bd62e826.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 ca62d18ca48b3dfa8 ce61425dae8331eef c506505ea77394bb5) p)) (cae661a1d79fbf701 e.1) (cae661a1d79fbf701 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s62r0t2 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 0 2) 33 :=
  SingleCatalog.placed _ caffb28dfafb116e6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c17651ed0e94ed6dd) (by decide)

theorem s62r1t2 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c2e9a3fd31aa0d11e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ca28cee0c71ed5453) (by decide)

theorem s62r2t2 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 2 2) 37 :=
  SingleCatalog.placed _ c02be46c3d0dfbf95 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c1409e52181b493fa) (by decide)

theorem s62r0t3 : Universal (PendantPivot.Growth (edge ceb3c105be85a9db3) 9 true 0 3) 35 :=
  SingleCatalog.placed _ ca26b091f6970c0e4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c0f476ac5c09aa80d) (by decide)

def cc5bf8c2fefb6d24c : Rule (edge cceaead147171f756) :=
  labelled_rule cceaead147171f756 c506505ea77394bb5 c7046dd18893c6378 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cf472ed6d338b2274) (by decide) (by decide)

theorem s63pruned (j e : ℕ) (small : 12+j<21) (enough : s63coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cceaead147171f756) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb330399d4671849e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c207f550a6d8913c2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6d2a12b5a8ed3ef6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @ceb8012e670ac73e9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1466a33944481ca8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc8bd21e6346e8395) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c29a573e1dff8b442 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c949291c90a077a6d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c2f00f92f120fb750 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @ceecd9fab2f885485) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c00dff2ff94d40e3e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c1ec18e685c85e8ac) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3a700d5ad4832e0a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c709c63df5d41cdf4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c1f84b4df35db4e36 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c5668fa83bea3880c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccafc0d48bf4afa3f (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @ccdfa5f8e0712c7a6) (by omega)

def ca48442d307d6453a : Rule (edge c40d7dbe591b672a4) :=
  labelled_rule c40d7dbe591b672a4 c9acb25bba401746c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c9bc640ea4fe2e23a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cd9359de3d78e822c : Universal (edge c5aaf4f324b801cc7) 12 :=
  LeafCertificates.relabel c5aaf4f324b801cc7 c8e090634c3e3b467 ([1, 0, 5, 6, 7, 8, 2, 3, 4]).get false (by decide) (by decide) (by exact @c92298e214d3ace6b) (by decide)

def c3e63251d57926b1b : Rule (edge c3d76af0b1828f164) :=
  labelled_rule c3d76af0b1828f164 c6c0a1490c0e079e7 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cdbe92392384505f7) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c5785fa2fdf37875c : Universal (edge c6e2dc833c15756e2) 22 :=
  by_window ([c40ce39eb16fe1471, c85448b02b9bfed48] : List (Rule (edge c6e2dc833c15756e2))).get 22 0 11 (by decide) (by decide)

def cffee3ccb69ba38cc : Rule (edge cd0a89d80e636aa8a) :=
  labelled_rule cd0a89d80e636aa8a cc378598b4ba8053f c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ce94f556605cda901) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem ca27f08df2f0eea2c : Universal (edge cedd8188756e990b6) 15 :=
  combine_pieces cedd8188756e990b6 c201e514e6f772433 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    15 2 (by exact @ccaa387d9cff05ee3) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c3f842a2e8a3c7b84 : Rule (edge c5e17c2195b933252) :=
  labelled_rule c5e17c2195b933252 cf64bc7608b37cc31 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c262d034123fabc23) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7125a2c44a84516c : Universal (edge c7cb0d60c6a4a5f58) 17 :=
  combine_pieces c7cb0d60c6a4a5f58 ca202796f33762123 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 2 (by exact @c7b66f2e7fc1e112e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1eb20786c46b717a : Rule (edge cd5e4aae4e4a8fd1c) :=
  labelled_rule cd5e4aae4e4a8fd1c c33de2af6074be0db c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cc8e6bf5c4dceb6d8) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8e982bfe7392b0ef : Rule (edge c8d3c7b1d81b96fae) :=
  labelled_rule c8d3c7b1d81b96fae c506505ea77394bb5 cb59a7c36241e32e2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c9a5245c34feb9495) (by decide) (by decide)

theorem s63r0t1 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 0 1) 31 :=
  SingleCatalog.placed _ ce42285c84011bae2 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c11676163831e64ac) (by decide)

theorem s63r1t1 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 1 1) 33 :=
  SingleCatalog.placed _ c7e3ea16a05a9f325 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @caa7e837b5be3f156) (by decide)

theorem s63r2t1 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 2 1) 35 :=
  SingleCatalog.placed _ c31ac2c37d6ac853f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c257c6c030002373b) (by decide)

theorem s63r3t1 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 3 1) 37 :=
  SingleCatalog.placed _ c36a05799f8af034a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c6bb76772e8d8e0eb) (by decide)

theorem s63r0t2 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 0 2) 33 :=
  SingleCatalog.placed _ c5108fa62476d9ef1 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c91a7161aa8f4fbf8) (by decide)

theorem s63r1t2 : Universal (PendantPivot.Growth (edge c40d7dbe591b672a4) 9 true 1 2) 35 :=
  SingleCatalog.placed _ c4d9d7ed7338ec89b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c477f0529fb53b777) (by decide)

theorem s64pruned (j e : ℕ) (small : 12+j<22) (enough : s64coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c27421a4b97358ed8) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccc55664eacb38772 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce81d1399dd753b90) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c13fd9203f90fa403 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c144bb1da18c02a04) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf31b458e047b7e7c (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc2c89c189858a8fc) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c459ffd3300f72610 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c0a4800685ef3cbb7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cbce4904b41651f2e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c180f85d6035205f2) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd62465fd618a8135 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c3739e50733b47e88) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0b76f448348509a7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c62efe85277576c0e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd0c567b2e5d8b120 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0b823e21da5cd7b9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c36314be56476f198 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cc8209279bf63d2cb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4fd2893593c2df34 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c1dfe36e0482dd139) (by omega)

def ca863eaedaa53bac8 : Rule (edge c8f2283c0d172506b) :=
  labelled_rule c8f2283c0d172506b c02fe48601bb71352 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c857df0bd5d1572ed) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7e06edcf253a87a4 : Rule (edge c055d5a50e0061a7d) :=
  labelled_rule c055d5a50e0061a7d c506505ea77394bb5 cf5b2bb61e92bf3b1 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c500ebb3f842d8b17) (by decide) (by decide)

def ce4adf977e84b90e0 : Rule (edge c055d5a50e0061a7d) :=
  labelled_rule c055d5a50e0061a7d c6908af8c87dfe9b6 c68812359351b2baa ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @c331594e8a717a60a) (by decide) (by decide)

def c6843efaf8b962d5f : Rule (edge c132456f66e24b7b1) :=
  labelled_rule c132456f66e24b7b1 ce8a0a1cb631e4fba c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c305ac25004a02f71) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5f3fe11265e88e80 : Rule (edge caa91047df0ef5f6a) :=
  labelled_rule caa91047df0ef5f6a c506505ea77394bb5 c1e8095d192df7ee9 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c529a20aa8e7fa51c) (by decide) (by decide)

def c7b7ad56f9ec02013 : Rule (edge ca5a0400fcc0e3d42) :=
  labelled_rule ca5a0400fcc0e3d42 c1e1b38264b56e193 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c495f297ca94c1ca2) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb2f066103c599517 : Rule (edge c8151c20f6c22c3b6) :=
  labelled_rule c8151c20f6c22c3b6 cdf1b14314bc4696b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c64b7e62d5e721bcb) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc459e244e3dcfc82 : Universal (edge cf684dc7788524fbe) 28 :=
  ScoreSeed.by_scores ([c540efe65ec45659f, cc01ee6e7867fe1ea, ca50c5e926450eba0] : List (Rule (edge cf684dc7788524fbe))).get 28 13 15 (by decide) (PortOrder.turn_middle (D:=edge cf684dc7788524fbe) (E:=edge cef4b32c279345c57) (by decide) c2afda5aa95748c67 (by decide))

theorem s64r5t0 : Universal (PendantPivot.Growth (edge c8f2283c0d172506b) 9 true 5 0) 40 :=
  SingleCatalog.placed _ cbebe078aa181b900 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c44cae700e3b73ac8) (by decide)

def cda4c388976ac797f : Rule (edge cd030d8c732312af1) :=
  labelled_rule cd030d8c732312af1 c89953a08ac09cd18 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c7537741b67113214) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c73337056ad7d744d : Rule (edge c93035bbfda910b41) :=
  labelled_rule c93035bbfda910b41 c506505ea77394bb5 cfe76d9c4c29f2858 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cb967dff619b61931) (by decide) (by decide)

def cd517eb52782cbfa9 : Rule (edge c93035bbfda910b41) :=
  labelled_rule c93035bbfda910b41 c6908af8c87dfe9b6 cd8f814d2fd1827e3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 14 (by exact @cad6b16d14ebaaee9) (by exact @c04d187479d9cc91e) (by decide) (by decide)

theorem c4ffb5cd9a453d2cc : Universal (edge c5b5d21c1d61d3b11) 14 :=
  combine_pieces c5b5d21c1d61d3b11 cd8f814d2fd1827e3 c318e866e782d32cc ([.inl 0, .inl 1, .inr 0, .inr 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @c04d187479d9cc91e) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c1c3e6a54c966e4e8 : Rule (edge c7f1f3846ce97174d) :=
  labelled_rule c7f1f3846ce97174d cd75822af5841820a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cff891a0e2b473125) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1fd8c53098deadcf : Rule (edge c4ce9c0f27587c0e0) :=
  labelled_rule c4ce9c0f27587c0e0 c506505ea77394bb5 cba705f7f8e32beb4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c100d95f62fb49c85) (by decide) (by decide)

def c86e94033fd0a393f : Rule (edge cadc0693998f63fc5) :=
  labelled_rule cadc0693998f63fc5 c8df6ff1683f4b84c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c82e2fca32f6ebbec) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5538767e61d2a764 : Rule (edge c7462eb297ffd9ed3) :=
  labelled_rule c7462eb297ffd9ed3 c506505ea77394bb5 c407a870823b2f25c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c315ca8698984288c) (by decide) (by decide)

theorem c292d99dc86729ad8 : Universal (edge c463ee6684486b174) 17 :=
  combine_pieces c463ee6684486b174 c5806b6cdb00745f1 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10, .inl 11]).get
    17 2 (by exact @cab73974c4147e596) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c76177eecb5d46703 : Rule (edge c153b3d2def4c6c1f) :=
  labelled_rule c153b3d2def4c6c1f c506505ea77394bb5 cf7fd93d9ed6fa88e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cf14e88769d42c9b7) (by decide) (by decide)

def c3ea327a9acb2e6d2 : Rule (edge c6cfb2477c1e0799d) :=
  labelled_rule c6cfb2477c1e0799d c506505ea77394bb5 cde46b717ee2c5b2b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c7f78d4d20ef3cf67) (by decide) (by decide)

def cd4d7bdf3236b677f : Rule (edge c625e8cfaee36c67e) :=
  labelled_rule c625e8cfaee36c67e c506505ea77394bb5 ce00d1b55a8630405 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c49094af608d938f9) (by decide) (by decide)

theorem s65pruned (j e : ℕ) (small : 12+j<21) (enough : s65coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c625e8cfaee36c67e) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ce9c86f6b933aae77 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c7b64dab138b38ef9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c41225ceebaf495c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cda5f381d4dc3894a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cab55b8f54549bfe3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce6530c9b9b46947d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c199ff3b3ec9f06ff (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c01cc5b87aab2cb81) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c9a882bcee27764b9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cbee194adf4de076c) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7a197c2009ac7b01 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c02ba58ef82f23692) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ceed7acd24c732993 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @cf1e3ceaa6937d5a1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd5cbe2a554f63dea (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c21bf55ca4a5bb7c7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c258bb2c5a01a79c6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c134039a492c5cca6) (by omega)

def c4b7dd7b283e55f03 : Rule (edge cc5ed544616ec76d3) :=
  labelled_rule cc5ed544616ec76d3 c9d4d242dce557d1c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @c0e8e819930d3c8e3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c4e563458497c943e : Rule (edge c3dad73b2ea875cc4) :=
  labelled_rule c3dad73b2ea875cc4 cc9feff8f1c33d86c c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cd31075e3c78f814c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c74d3d9f2f4623cec : Universal (edge c621e0f21f47ff3e0) 24 :=
  by_window ([cd2bcf961d05c4961, cdb8b9ec4a31f14b4] : List (Rule (edge c621e0f21f47ff3e0))).get 24 0 12 (by decide) (by decide)

def c243fff38bf0f074b : Rule (edge c6811f869cf61b4a4) :=
  labelled_rule c6811f869cf61b4a4 ca5af0eb57570b72a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c0630550c3ba1033a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cf6409f852b0aabeb : Universal (edge cd4799f53d1d2ced0) 19 :=
  combine_pieces cd4799f53d1d2ced0 c10e8de37162024e6 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 2 (by exact @c2be44a18c1a242c8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c4423589123ada8c4 : Rule (edge c85acf0e5e55397cc) :=
  labelled_rule c85acf0e5e55397cc c1e2322dcc7aee34a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cd43a8f8d93710505) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cca681d4d8b451797 : Rule (edge c7d61fc76db51fe88) :=
  labelled_rule c7d61fc76db51fe88 c506505ea77394bb5 c473430705866f771 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c1e1570fc5c230590) (by decide) (by decide)

def c0ec60dc8359f196f : Rule (edge c7d61fc76db51fe88) :=
  labelled_rule c7d61fc76db51fe88 c6908af8c87dfe9b6 ca202796f33762123 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cad6b16d14ebaaee9) (by exact @c7b66f2e7fc1e112e) (by decide) (by decide)

theorem ce19d55d9a74ecf07 : Universal (edge c534d56bb2cc83ab0) 38 :=
  SingleCatalog.equal_score ([ca5cca46c7baeb778] : List (Rule (edge c534d56bb2cc83ab0))).get cc203240742e83744 19 true (by decide) (by decide) (by decide)

def caf2d34225c05ab0b : Rule (edge c1b8960647ebf9d3c) :=
  labelled_rule c1b8960647ebf9d3c c5c08641adc02aae3 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cb3c6c36f068e7991) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce221c1ef5968b921 : Rule (edge c7d88a1d1f949316c) :=
  labelled_rule c7d88a1d1f949316c c333a878e83ea8d96 cfcb6c1aced703f8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 12 (by exact @c23283b870e88006f) (by exact @c1091320fc03ca5af) (by decide) (by decide)

def c9b3b6cbdd8c57184 : Rule (edge cd88bcbee2f93c75f) :=
  labelled_rule cd88bcbee2f93c75f c506505ea77394bb5 caa3a0658c6c9e5c6 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c341a6eb27e1d527f) (by decide) (by decide)

def ca365938f424eef66 : Rule (edge c927c0065326ba95a) :=
  labelled_rule c927c0065326ba95a c333a878e83ea8d96 c47be965b5c2aca4b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    3 11 (by exact @c23283b870e88006f) (by exact @cb8db8dc45e564eaa) (by decide) (by decide)

def ceca333f25ac29840 : Rule (edge cabd6a5deeffa83ba) :=
  labelled_rule cabd6a5deeffa83ba c8358cf56b8e2a36a c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c365545e2ad89ee73) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca357bbe25dbe0a61 : Rule (edge ce23b31bdc404c2ee) :=
  labelled_rule ce23b31bdc404c2ee c4038fb9b25c265fd cfcb6c1aced703f8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @c1091320fc03ca5af) (by decide) (by decide)

theorem cb2523dc7e29783c9 : Universal (edge cca2ae9f6c98422b0) 18 :=
  combine_pieces cca2ae9f6c98422b0 cff0e4ea03c999948 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 2 (by exact @cd58846edaaf450d8) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cede9b528c9b3f750 : Rule (edge c53ae8c6b386c16cd) :=
  labelled_rule c53ae8c6b386c16cd c9028d8e87110d0e2 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c58b2add556ac4a1b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c784ff8b30263a22f : Rule (edge ca59226d7a6dae0a6) :=
  labelled_rule ca59226d7a6dae0a6 c23c160a343dda29e cfcb6c1aced703f8e ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inl 3, .inl 4]).get
    5 12 (by exact @c3eac7d81e22cfc6b) (by exact @c1091320fc03ca5af) (by decide) (by decide)

def c92d0406f9cee91df : Rule (edge ca59226d7a6dae0a6) :=
  labelled_rule ca59226d7a6dae0a6 c6908af8c87dfe9b6 cb2120730935b0846 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 17 (by exact @cad6b16d14ebaaee9) (by exact @c8fbf0420498ee364) (by decide) (by decide)

theorem cc2dd29a6802307d8 : Universal (edge ced10fce7b9c02fbb) 12 :=
  LeafCertificates.relabel ced10fce7b9c02fbb ce00d1b55a8630405 ([0, 1, 4, 5, 6, 7, 8, 9, 10, 2, 3]).get false (by decide) (by decide) (by exact @c49094af608d938f9) (by decide)

theorem c42cca0adca6db7d2 : Universal (edge cdd7ee805be353c3b) 14 :=
  by_window ([c51938141cd7196e2, c02d3e0372a057dda] : List (Rule (edge cdd7ee805be353c3b))).get 14 0 7 (by decide) (by decide)

theorem cf734b453addadcc2 : Universal (edge c91e3d9979e00db3f) 20 :=
  combine_pieces c91e3d9979e00db3f cb0f968c60096dc3f c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 2 (by exact @c880f4ef1dc3e62a6) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c6591c73819259b41 : Universal (edge cd9805a6cfb41e1eb) 40 :=
  by_window ([cd96c113ca5bd48d0, c9a64381bb726a1d6] : List (Rule (edge cd9805a6cfb41e1eb))).get 40 0 20 (by decide) (by decide)

theorem ce914cf39f732f48e : Universal (edge c914bbc9e85c7e057) 42 :=
  by_window ([c573f16e248457699, c126e1feca7990c28] : List (Rule (edge c914bbc9e85c7e057))).get 42 0 20 (by decide) (by decide)

def c97d342b42e32ef3b : Rule (edge c862827ba85db849c) :=
  labelled_rule c862827ba85db849c c506505ea77394bb5 cbd1b57d938a21333 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ce97c636709631f6a) (by decide) (by decide)

def c09e0a722fa0d1120 : Rule (edge cfd1bcff24164a5bd) :=
  labelled_rule cfd1bcff24164a5bd c506505ea77394bb5 c461b4d3aaead99f2 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c000050fae6ce4ca0) (by decide) (by decide)

def c59623d41eeef7d01 : Rule (edge cf444714d7427b2cd) :=
  labelled_rule cf444714d7427b2cd c506505ea77394bb5 c8d5e97812bf0a932 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c2775757a15251ba2) (by decide) (by decide)

def c9c729c8a390bbef6 : Rule (edge ce9c6d8355c729772) :=
  labelled_rule ce9c6d8355c729772 c6a2e3bcf0fe89b56 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c0c6311defca3b1d3) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c0b106ae2659b1d04 : Universal (edge c6e400a64c2349b05) 24 :=
  by_window ([cb1d8f362cb178463, cf7db7092a4edc036] : List (Rule (edge c6e400a64c2349b05))).get 24 0 12 (by decide) (by decide)

def c28209e122cdb759e : Rule (edge c23d7709ebc0ff6ac) :=
  labelled_rule c23d7709ebc0ff6ac c506505ea77394bb5 cec06433a56632fca ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c627ebdaca6ad7591) (by decide) (by decide)

noncomputable def c4c17d55769a1d3b1 : PortOrder.Rule (edge c3523ec1b4b354321) :=
  PortOrder.labelled c3523ec1b4b354321 (PortOrder.four 0 4 16 0) (PortOrder.four 0 4 19 0) (PortOrder.four 0 20 19 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c239a3e2077343f70 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 c239a3e2077343f70 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @ce8d3e343af343feb) (by exact @c7227043c9b76d235))
    c66e4a406188784ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c3523ec1b4b354321.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 c239a3e2077343f70 c506505ea77394bb5) p)) (c66e4a406188784ad e.1) (c66e4a406188784ad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s66r0t1 : Universal (PendantPivot.Growth (edge c2b30ac6118967297) 8 true 0 1) 32 :=
  SingleCatalog.placed _ c468024a1b1b4fc44 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc14414578342ea2d) (by decide)

def c4719a0331bd82a52 : Rule (edge c253f31ce6ef0f941) :=
  labelled_rule c253f31ce6ef0f941 c47cef250fe462874 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    13 0 (by exact @cd6daad1793b9c033) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c19c51ceb70b95ba2 : Rule (edge c01c10b7e4813b429) :=
  labelled_rule c01c10b7e4813b429 c966f656cc188a497 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c04c4c15a19800349) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c618a97d57f034310 : Rule (edge c54f10de3bfe272c1) :=
  labelled_rule c54f10de3bfe272c1 c96db14c3fb6328aa c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c32f7cbdfcda2424a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c2addad96334cbbe1 : Universal (edge c0abd93bae20e6637) 24 :=
  by_window ([cfd255049ab3e4f5e, c50b1b1c91b3a00df] : List (Rule (edge c0abd93bae20e6637))).get 24 0 12 (by decide) (by decide)

theorem c6f396ed85fb65a54 : Universal (edge c80f6c1266ccd8b63) 18 :=
  combine_pieces c80f6c1266ccd8b63 c7e19e72c8d6b7248 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c4ea2f542128a7e6d) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c717ea88037da1bdf : Universal (edge c57a2910ef7332e22) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c57a2910ef7332e22))).get ([ca60b23e4cc122c3f] : List (PortOrder.Rule (edge c57a2910ef7332e22))).get 34 17 (by decide) (by decide) (by decide)

theorem c6cadb21668367e51 : Universal (edge ce607f6107a187d08) 22 :=
  ScoreSeed.by_scores ([c35b76923dbbf638f, c4817390afdcf2ef5, c1181cb6c9799a9b8] : List (Rule (edge ce607f6107a187d08))).get 22 6 11 (by decide) cbd2d9fc6d870a1c4

def cdbfe4e0aeec0f050 : Rule (edge c3b86c31f4d9ef1b4) :=
  labelled_rule c3b86c31f4d9ef1b4 c0547b9d78cc9029b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c789ac174f73e555e) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c17a3c85f6c0fea55 : Rule (edge cb8fe448ecfa5f0e8) :=
  labelled_rule cb8fe448ecfa5f0e8 c506505ea77394bb5 c4350ccf508f5efa5 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c00d96cea9047fc95) (by decide) (by decide)

def ce4c2a1526347efe6 : Rule (edge cb8fe448ecfa5f0e8) :=
  labelled_rule cb8fe448ecfa5f0e8 cec283a8c2c9e09d3 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @c94f7ea66cb49f6e4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1c1f5698c4bec6e3 : Rule (edge c39ba9d154ddb6f02) :=
  labelled_rule c39ba9d154ddb6f02 c506505ea77394bb5 c3e35ed1dfde9273b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cc393d2bbd140665c) (by decide) (by decide)

theorem c6542e42fb7fb5a94 : Universal (edge cbb980ef19fedfc77) 40 :=
  by_window ([cc8fd5cbe2228732b, c72c1bd8d5ba63f5c] : List (Rule (edge cbb980ef19fedfc77))).get 40 0 20 (by decide) (by decide)

theorem cc99074605f8ff659 : Universal (edge ca268bdedab661bf2) 42 :=
  by_window ([ce1d2c8e7139016eb, c941b11ebdf7133e6] : List (Rule (edge ca268bdedab661bf2))).get 42 0 20 (by decide) (by decide)

def c95e315ac3ca1d4bc : Rule (edge cf15e88f92b5519f3) :=
  labelled_rule cf15e88f92b5519f3 c506505ea77394bb5 c110150349913903e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c6a85fe8014124196) (by decide) (by decide)

theorem c82a80f8012dde9d4 : Universal (edge c4af5bd268309c073) 18 :=
  by_window ([caca61f84fa33b5d2, c71130bba3be57545, cb32717ceeef83612] : List (Rule (edge c4af5bd268309c073))).get 18 0 9 (by decide) (by decide)

theorem c9d2cdf8b194cbe4d : Universal (edge cd47554fa18260fdc) 21 :=
  by_window ([cc7e734492fc35fa8, cf2d0a0d93bbf7c47, cd3930aeeae29c53e] : List (Rule (edge cd47554fa18260fdc))).get 21 0 9 (by decide) (by decide)

theorem c5f786fa4aa5c8e81 : Universal (edge cd3947a38af4d321a) 22 :=
  by_window ([c4454622dce2523b7, c075a5b03f01d5102] : List (Rule (edge cd3947a38af4d321a))).get 22 0 11 (by decide) (by decide)

def c834502224daf33a9 : Rule (edge c49a51d1dc52b9e09) :=
  labelled_rule c49a51d1dc52b9e09 ce7eb095e05c2b9bb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c9b71d9aeb912d8fa) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c374adaf32c7290dd : Universal (edge c21b6e05bc4734963) 24 :=
  by_window ([c23f74b05466f6735, c408af07ec97c4e12, c2e827ad9c5337263] : List (Rule (edge c21b6e05bc4734963))).get 24 0 11 (by decide) (by decide)

def c73c679fc8828ba28 : Rule (edge c9382cab5fb4d5704) :=
  labelled_rule c9382cab5fb4d5704 c506505ea77394bb5 c6c2c18bb18306a43 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd1aec587d8309ce6) (by decide) (by decide)

noncomputable def c09a524341fbbddf8 : PortOrder.Rule (edge c2221a74d52d32541) :=
  PortOrder.labelled c2221a74d52d32541 (PortOrder.four 0 4 16 0) (PortOrder.four 0 4 19 0) (PortOrder.four 0 20 19 0)
    (PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ca368785afc1c6d1c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c34c485c6517dd893 ca368785afc1c6d1c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c1b081e799af32f1d) (by exact @c6b73a522f3a4ace1) (by exact @c7227043c9b76d235))
    c66e4a406188784ad (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2221a74d52d32541.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c34c485c6517dd893 ca368785afc1c6d1c c506505ea77394bb5) p)) (c66e4a406188784ad e.1) (c66e4a406188784ad e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c4e36d5bb57bdbac7 : Universal (edge c850b2369eddfa775) 18 :=
  by_window ([c53b86cec9f72303f, ccc97d46ced0fb3d2] : List (Rule (edge c850b2369eddfa775))).get 18 0 9 (by decide) (by decide)

theorem c5a51dad470304987 : Universal (edge cba15b302c770cfea) 13 :=
  LeafCertificates.relabel cba15b302c770cfea c47cef250fe462874 ([1, 0, 8, 7, 9, 2, 3, 4, 5, 6, 10, 11]).get false (by decide) (by decide) (by exact @cd6daad1793b9c033) (by decide)

theorem ca0d50e8a5bb853df : Universal (edge cba43a8636f72a1f6) 15 :=
  LeafCertificates.relabel cba43a8636f72a1f6 c966f656cc188a497 ([1, 0, 8, 7, 9, 2, 3, 4, 5, 6, 10, 11, 12]).get false (by decide) (by decide) (by exact @c04c4c15a19800349) (by decide)

def cd60c33e09e6fd447 : Rule (edge cf5e872a498fe2c5d) :=
  labelled_rule cf5e872a498fe2c5d ce2965a2afbbc3199 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c1bce6ee2f7495750) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7561617e9b2f93d3 : Universal (edge c532b3ac500d8b11c) 23 :=
  by_window ([ce360f30d30abd2e5, c30cd26b362fd0284] : List (Rule (edge c532b3ac500d8b11c))).get 23 0 11 (by decide) (by decide)

theorem c99276c6301f6e218 : Universal (edge cd690ae90d36c11e8) 19 :=
  combine_pieces cd690ae90d36c11e8 c9c4d29da06de647b ca62d18ca48b3dfa8 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    19 4 (by exact @c915f7962654f40ad) (by exact @c0438b30a0b68fe7b) (by decide) (by decide)

def cb4ccd3eb8648dd8e : Rule (edge c59bb507f1df969ef) :=
  labelled_rule c59bb507f1df969ef ca7041f2c8a3cbc40 c7e19e72c8d6b7248 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    6 18 (by exact @c7ef576e8d13563da) (by exact @c4ea2f542128a7e6d) (by decide) (by decide)

theorem c92dc0c6733024caf : Universal (edge c9bb11053581b48a4) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9bb11053581b48a4))).get ([c2dbf1a39ab6c9c13] : List (PortOrder.Rule (edge c9bb11053581b48a4))).get 34 17 (by decide) (by decide) (by decide)

def c3c2df47265b11c51 : Rule (edge c0eab5f88fc932349) :=
  labelled_rule c0eab5f88fc932349 c8b731cf1b36b948b c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    16 0 (by exact @c7035ca10ac99c198) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb623590152ec9d48 : Rule (edge c8ee3f1bb375504e4) :=
  labelled_rule c8ee3f1bb375504e4 c9d7c0b6dafc0d6d8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    22 0 (by exact @c9c01ab9aa3faf6b2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8c021c542ef23024 : Universal (edge c9043d86712a37355) 23 :=
  by_window ([c344fe8dbf78c84ac, ca5b4d39d83db7268] : List (Rule (edge c9043d86712a37355))).get 23 0 11 (by decide) (by decide)

theorem c55ee2091fa03103e : Universal (edge ce5221e430569be44) 21 :=
  ScoreSeed.by_scores ([c300953d0671d9f01, c2398c169aad2d429, c45fcc24183b83584] : List (Rule (edge ce5221e430569be44))).get 21 5 10 (by decide) c5dcf3785ea15f34a

theorem cd8f90b391b188a6c : Universal (edge c8104381b255ee87c) 24 := by
  intro V _ R law room; exact single c21a80ce88045de20 R law (by change 24≤_; omega)

def c9935f2f2958eea3e : Rule (edge caa6023442428462e) :=
  labelled_rule caa6023442428462e c506505ea77394bb5 c35673cf08a740a2c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c4b69c6de2392a29e) (by decide) (by decide)

def c814d0b80a5856390 : Rule (edge ce1cb98a41093659a) :=
  labelled_rule ce1cb98a41093659a c506505ea77394bb5 c0dfa17f12ad8648a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 9 (by exact @c7227043c9b76d235) (by exact @c6da8471323b51d3a) (by decide) (by decide)

theorem cc4706b7c72517c9d : Universal (edge cb8c8a06945caf478) 40 :=
  by_window ([cc1c364d433122bc5, c000bda07b5b26f35] : List (Rule (edge cb8c8a06945caf478))).get 40 0 20 (by decide) (by decide)

theorem c5204234368bb6b0b : Universal (edge c58222d5a480186a9) 42 :=
  by_window ([c8f96532e5da73710, ca42624bd876ccdf5] : List (Rule (edge c58222d5a480186a9))).get 42 0 20 (by decide) (by decide)

def cd5584878dc8b2a4f : Rule (edge cba9285e57a37f963) :=
  labelled_rule cba9285e57a37f963 c506505ea77394bb5 cbcc62dd3bfe4b86f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @cfdd38fbbd2f9256d) (by decide) (by decide)

theorem c64067856b14138e2 : Universal (edge c2915f34f12035e6a) 18 :=
  by_window ([c9b826afd9480fa33, cee3a42bc17e76041, c30b24a16fdfb2b31] : List (Rule (edge c2915f34f12035e6a))).get 18 0 8 (by decide) (by decide)

theorem caebba255383e2885 : Universal (edge c9f1786ff7be1a760) 14 :=
  combine_pieces c9f1786ff7be1a760 c91302c306f2abd8e c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    14 2 (by exact @cee115690383a8ec5) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def ce348ed9d4268bf03 : Rule (edge c4c70573a71a1d9a7) :=
  labelled_rule c4c70573a71a1d9a7 c506505ea77394bb5 c54f6bdf5769543db ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c9b0d5899b512b0ff) (by decide) (by decide)

def cbe823f2920ee895a : Rule (edge c2416a0b978751b3b) :=
  labelled_rule c2416a0b978751b3b c688633e7a1e147dd c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c98fdf8d6b2955140) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cc59fcac2be44b8b8 : Universal (edge cf782371f2e825ba7) 20 :=
  by_window ([cbf7e2a10e749fb8c, c044b209d0e679f1d, c5751455906786c18] : List (Rule (edge cf782371f2e825ba7))).get 20 8 0 (by decide) (by decide)

theorem c4d016ae8469d65d6 : Universal (edge c47f8c6186dfeed1a) 41 :=
  PortOrder.by_crossing ([c461fd9e716036fe5] : List (Rule (edge c47f8c6186dfeed1a))).get ([c75d2c59205c32060] : List (PortOrder.Rule (edge c47f8c6186dfeed1a))).get 41 20 (by decide) (by decide) (by decide)

theorem c8a88f5428e751195 : Universal (edge ccbbd32d2a5d90fcf) 16 :=
  by_window ([cabb179e8ccc1f1c1, c626dfb24a4ae8021, cdf7508cd9e292b4c, c2c37e3c976aceaea] : List (Rule (edge ccbbd32d2a5d90fcf))).get 16 0 8 (by decide) (by decide)

theorem cb6c97d352ec45ba4 : Universal (edge ce8c7a1046f98bcad) 19 :=
  by_window ([c952f2435bdb25605, c3197ac6c307c8f03, c2ed2148434ae6910] : List (Rule (edge ce8c7a1046f98bcad))).get 19 0 8 (by decide) (by decide)

theorem cc0097e4f9614d104 : Universal (edge cc92e3d985dd32e99) 20 :=
  by_window ([c65169524593fc5db, cbb4d34abcc743af1, c678cf2eb4ca2d72b] : List (Rule (edge cc92e3d985dd32e99))).get 20 0 10 (by decide) (by decide)

def cc272fa213436b4b0 : Rule (edge cd942126bf422492f) :=
  labelled_rule cd942126bf422492f c2f65a7a22dd75ca5 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c1b55a186cd989dd6) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cbfe8c44d5a740ef7 : Universal (edge caa81311501bf72ae) 23 :=
  by_window ([c4dfa500217c2268d, cca5bd0cb2e421f8c, cc5e2350077605601] : List (Rule (edge caa81311501bf72ae))).get 23 0 10 (by decide) (by decide)

theorem c95eb03c5b4b0b727 : Universal (edge c853363fb582b2a90) 25 :=
  by_window ([c572cc841f4424bdd, ced5a5b63cc10b7bc, c36f18c7b2c8c014a] : List (Rule (edge c853363fb582b2a90))).get 25 7 0 (by decide) (by decide)

theorem c94b634604ff49df9 : Universal (edge c7643cd2978628243) 21 :=
  by_window ([c4b5d74802dbe9d53, c9fb59447533b72ba] : List (Rule (edge c7643cd2978628243))).get 21 0 10 (by decide) (by decide)

def cb6232f0f9f1466ed : Rule (edge c12c2c7b49010246c) :=
  labelled_rule c12c2c7b49010246c cb1a7fea5ea74f448 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cdca3a2380ca4f45e) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb565fb5837621b1f : Universal (edge c2a6a3971531a23fd) 23 :=
  by_window ([cb574e5aa20c063a1, ca59d092b3ec3ccb4, c179554eac174c059] : List (Rule (edge c2a6a3971531a23fd))).get 23 0 10 (by decide) (by decide)

def c398ac2d507363e2f : Rule (edge cb74cf409d4639be6) :=
  labelled_rule cb74cf409d4639be6 c506505ea77394bb5 c655a535b44cceb3d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @ce331480b8735d1fa) (by decide) (by decide)

theorem c41446823b9a49eb4 : Universal (edge c0ecd0c755edcd326) 28 :=
  ScoreSeed.by_scores ([c61557c9348e97fb0, c0d01d38521f7ee0e] : List (Rule (edge c0ecd0c755edcd326))).get 28 12 15 (by decide) c68b1e4eef8175a04

def c0a00eec0b04a4154 : Rule (edge c1aca5d5aabaf93e1) :=
  labelled_rule c1aca5d5aabaf93e1 c506505ea77394bb5 c1e6d666e3cf8c6b4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c5b9b5afe346c5718) (by decide) (by decide)

def c0c71b794cfa15e50 : Rule (edge c1aca5d5aabaf93e1) :=
  labelled_rule c1aca5d5aabaf93e1 ce7958b67b4d8b11b c4309eb68c944f112 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 16 (by exact @c61f5e214561d07a1) (by exact @c45bec61bbd09277b) (by decide) (by decide)

def c4f500a0df20ebd06 : Rule (edge c2553ae79e24016b7) :=
  labelled_rule c2553ae79e24016b7 c506505ea77394bb5 ca24221907fe3386d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c3ca5ea5d47128f0b) (by decide) (by decide)

def c2a62a16d43ed0a5d : Rule (edge cf432c0997adeba48) :=
  labelled_rule cf432c0997adeba48 c506505ea77394bb5 cffee599a001c8e25 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ca329186074671fe6) (by decide) (by decide)

def c7b0e92e100d26524 : Rule (edge c7038cf8026bbe264) :=
  labelled_rule c7038cf8026bbe264 c506505ea77394bb5 c6823283ad5c57374 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ccb144b3f5b2a4442) (by decide) (by decide)

def c26d61356bf83d28d : Rule (edge c40dc51d365748b56) :=
  labelled_rule c40dc51d365748b56 c506505ea77394bb5 cafe5daf6db1cc536 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c168efeb62f82fab1) (by decide) (by decide)

def cf6d4bcbcdf15d1de : Rule (edge c8b72b29964ea57bf) :=
  labelled_rule c8b72b29964ea57bf c506505ea77394bb5 c0bf4eeb822f19d22 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    0 10 (by exact @c7227043c9b76d235) (by exact @c8f97ce2f6320f764) (by decide) (by decide)

def c8a4f239052b3e30b : Rule (edge cabba2ad7930d3572) :=
  labelled_rule cabba2ad7930d3572 c506505ea77394bb5 cc8b04691798fd059 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @cc306cfebb35c62d7) (by decide) (by decide)

def ca850772067bf1086 : Rule (edge c185926d418f1c801) :=
  labelled_rule c185926d418f1c801 c506505ea77394bb5 cb3a46a84df3f7e3f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c8da350a346848840) (by decide) (by decide)

theorem c34829c4bb839ae6a : Universal (edge c910a152a2ea8c800) 33 :=
  PortOrder.by_crossing ([c7722d339557db8be] : List (Rule (edge c910a152a2ea8c800))).get ([cf4386d9bed963da5] : List (PortOrder.Rule (edge c910a152a2ea8c800))).get 33 16 (by decide) (by decide) (by decide)

theorem c845cf400698b2c9c : Universal (edge c9e43037b593537ca) 35 :=
  PortOrder.by_crossing ([c6540cc82103516ba] : List (Rule (edge c9e43037b593537ca))).get ([c007c88d3fddcfab2] : List (PortOrder.Rule (edge c9e43037b593537ca))).get 35 17 (by decide) (by decide) (by decide)

def c9705ded556f14ecc : Rule (edge c47a6479a80386d5f) :=
  labelled_rule c47a6479a80386d5f cff50d120a525c61f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c48acc8e976cee1f3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5c8b26cfddd3abe4 : Rule (edge c527f608a0d684ac2) :=
  labelled_rule c527f608a0d684ac2 c506505ea77394bb5 cd8fae599bf1ff1a7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c78dd04805852dcc2) (by decide) (by decide)

theorem c62736b63938a8ba5 : Universal (edge ca2ef3ebc1e74bbdb) 33 :=
  PortOrder.by_crossing ([c4f8c2180c465b858] : List (Rule (edge ca2ef3ebc1e74bbdb))).get ([c972546d87bcfab2a] : List (PortOrder.Rule (edge ca2ef3ebc1e74bbdb))).get 33 16 (by decide) (by decide) (by decide)

theorem cbf7ad73ec6ebac4f : Universal (edge ca6460abbde872ff6) 35 :=
  PortOrder.by_crossing ([c538be78b733782c1] : List (Rule (edge ca6460abbde872ff6))).get ([cd639604a44781287] : List (PortOrder.Rule (edge ca6460abbde872ff6))).get 35 17 (by decide) (by decide) (by decide)

theorem c4cece86813d16a81 : Universal (edge cba8c5e65e247fc78) 33 :=
  PortOrder.by_crossing ([cfe00c07c9b645ea3] : List (Rule (edge cba8c5e65e247fc78))).get ([c0bf8a2917c1b42b0] : List (PortOrder.Rule (edge cba8c5e65e247fc78))).get 33 16 (by decide) (by decide) (by decide)

theorem cf6ccad3983591888 : Universal (edge c3ff68782138a0156) 24 :=
  PortOrder.by_crossing ([c28885d9abdf63fbf, c516a3f0a40e5ba4d, c4a060c4d988e9204] : List (Rule (edge c3ff68782138a0156))).get ([cfad5ce935c76ee3e] : List (PortOrder.Rule (edge c3ff68782138a0156))).get 24 12 (by decide) (by decide) (by decide)

theorem cdb17d778cc0c2b37 : Universal (edge c2cd4f4f3d627bd94) 26 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2cd4f4f3d627bd94))).get ([cdc523ad82405b666] : List (PortOrder.Rule (edge c2cd4f4f3d627bd94))).get 26 13 (by decide) (by decide) (by decide)

theorem c9022df6e5f38c10c : Universal (edge c24c4f136c06cf3dc) 28 :=
  ScoreSeed.by_scores ([c3d4d267405a3ce02, ce296e04070bc5a4d] : List (Rule (edge c24c4f136c06cf3dc))).get 28 12 15 (by decide) c898dcc4ad6a20b9c

def c317ab062231dfa4f : Rule (edge cd09ff1aa5e051874) :=
  labelled_rule cd09ff1aa5e051874 c506505ea77394bb5 ccb7cb8708f4ebe6d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @cc595767fab2a1860) (by decide) (by decide)

theorem c522cf1c74d00359f : Universal (edge c5be2fc4b776c640f) 17 :=
  combine_pieces c5be2fc4b776c640f c4423a36a263db833 c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr 0, .inr 1, .inr 2, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    17 4 (by exact @c1168ab1c214af75d) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

def c923cb80a5e2e3e57 : Rule (edge c93f309edc2b23d20) :=
  labelled_rule c93f309edc2b23d20 c506505ea77394bb5 c53d319e5bd38f2c0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c0fe5311e337278fb) (by decide) (by decide)

def ccb1fb7c82a911f71 : Rule (edge c3a4e254d3a4bdfe0) :=
  labelled_rule c3a4e254d3a4bdfe0 c506505ea77394bb5 c868a51976eeb93dc ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c5fe7bbcf3ca29407) (by decide) (by decide)

def c99a0694825cdfcbf : Rule (edge c87aaa64551350fce) :=
  labelled_rule c87aaa64551350fce c506505ea77394bb5 c03ceafe40b2159c0 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cfa8c515a9c9a9ce9) (by decide) (by decide)

def cf3a593185898f9ec : Rule (edge c896d2bc18c345cc4) :=
  labelled_rule c896d2bc18c345cc4 c506505ea77394bb5 c6707848fef316b39 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbb4aa1f44642db1f) (by decide) (by decide)

def c332a0a3046a4cb20 : Rule (edge c4a54ad2acf0df7a7) :=
  labelled_rule c4a54ad2acf0df7a7 c506505ea77394bb5 cd82a23a2c0bb311b ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c5c7cb094af3b8728) (by decide) (by decide)

def c7eab4a28f0ebe5c4 : Rule (edge ce599af90d21574f1) :=
  labelled_rule ce599af90d21574f1 c506505ea77394bb5 ce268eb96780d4548 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19), .inr (.inl 20)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbc5089b2fb8e79fa) (by decide) (by decide)

def c68aed907a4e39cfb : Rule (edge c50896657a08b8292) :=
  labelled_rule c50896657a08b8292 c506505ea77394bb5 c71a93ab2fe28d6ce ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c06c554aa547091fa) (by decide) (by decide)

def c2eaeaccaf29bca50 : Rule (edge c8ab36a4aa769cf46) :=
  labelled_rule c8ab36a4aa769cf46 c506505ea77394bb5 c6f0bca9184e14d28 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cfe3e2f6d07d9494a) (by decide) (by decide)

noncomputable def c8554277f8911df98 : PortOrder.Rule (edge ce0722814ce2522a4) :=
  PortOrder.labelled ce0722814ce2522a4 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 ceb669c1785694954 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 ceb669c1785694954 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @cb68e7a06853e589e) (by exact @c7227043c9b76d235))
    c58cc494547abe7dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ce0722814ce2522a4.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 ceb669c1785694954 c506505ea77394bb5) p)) (c58cc494547abe7dc e.1) (c58cc494547abe7dc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c7cdc7af492007e00 : Universal (edge cc1e67d29c695a11b) 39 :=
  PortOrder.by_crossing ([c09304be47c3fda96] : List (Rule (edge cc1e67d29c695a11b))).get ([c7cc24ed51a92cfe7] : List (PortOrder.Rule (edge cc1e67d29c695a11b))).get 39 19 (by decide) (by decide) (by decide)

theorem c885aba97b004df60 : Universal (edge cb10029f8c5014bad) 41 :=
  PortOrder.by_crossing ([cb2b471294cfd7c3e] : List (Rule (edge cb10029f8c5014bad))).get ([c86840ca9bb05cb2a] : List (PortOrder.Rule (edge cb10029f8c5014bad))).get 41 20 (by decide) (by decide) (by decide)

theorem caa07fe77585a28f8 : Universal (edge cb636cbaa71070ae1) 18 :=
  by_window ([c109e152756b329e6, c74f23c18c23a4e3b, cbd9d12fcd3c570de] : List (Rule (edge cb636cbaa71070ae1))).get 18 0 8 (by decide) (by decide)

def c9e3431372c0caaaf : Rule (edge c8eb7011e6bb31e66) :=
  labelled_rule c8eb7011e6bb31e66 c506505ea77394bb5 cbeb5ed2c7653b3df ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @ce3fb25fb7ea81e6d) (by decide) (by decide)

def c4b8cd3bc5208aee8 : Rule (edge cbc1048bd6cd0b52b) :=
  labelled_rule cbc1048bd6cd0b52b c506505ea77394bb5 c1a3fa5e41c9e95fc ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cf3e1dee82854da47) (by decide) (by decide)

noncomputable def cec4aea3591e16731 : PortOrder.Rule (edge ccaa7f23356816cb5) :=
  PortOrder.labelled ccaa7f23356816cb5 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c2f66b3ef45e43501 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c2f66b3ef45e43501 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c31833c32f4f980fd) (by exact @c7227043c9b76d235))
    c58cc494547abe7dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccaa7f23356816cb5.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c2f66b3ef45e43501 c506505ea77394bb5) p)) (c58cc494547abe7dc e.1) (c58cc494547abe7dc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c2d9f28a13d23a939 : Universal (edge cdcec30c02fc4b14b) 39 :=
  PortOrder.by_crossing ([c485df94b55805a2f] : List (Rule (edge cdcec30c02fc4b14b))).get ([c917f66852ac684b6] : List (PortOrder.Rule (edge cdcec30c02fc4b14b))).get 39 19 (by decide) (by decide) (by decide)

def c373fac7d24736205 : Rule (edge c597ec5fbec035c83) :=
  labelled_rule c597ec5fbec035c83 c506505ea77394bb5 c89e71a71655e45bb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c4e74aecbd4087f08) (by decide) (by decide)

def c763c8d33b026b3ee : Rule (edge c9178c841c530038c) :=
  labelled_rule c9178c841c530038c c506505ea77394bb5 ccf9ced4453ff3e85 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cfc50ed1d4e2953b2) (by decide) (by decide)

noncomputable def cd87e34591004f7ba : PortOrder.Rule (edge c30026c29f5f73d90) :=
  PortOrder.labelled c30026c29f5f73d90 (PortOrder.four 0 4 14 0) (PortOrder.four 0 6 17 0) (PortOrder.four 0 20 17 0)
    (PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c1936f112e06d4be9 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 caa9b670edd814cb1 c1936f112e06d4be9 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c834a1ebfbea65086) (by exact @c6cb9d49c66bcfd6b) (by exact @c7227043c9b76d235))
    c58cc494547abe7dc (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c30026c29f5f73d90.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 caa9b670edd814cb1 c1936f112e06d4be9 c506505ea77394bb5) p)) (c58cc494547abe7dc e.1) (c58cc494547abe7dc e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

def c3a7f29259eb85a2e : Rule (edge c4398c0d5ae821fc6) :=
  labelled_rule c4398c0d5ae821fc6 c506505ea77394bb5 ce577777ef4b7fcf2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c9cf40e2d910c7f6d) (by decide) (by decide)

def c5334b5359aa76901 : Rule (edge c202e76f850684c3c) :=
  labelled_rule c202e76f850684c3c c3b37e9ec159caecb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    21 0 (by exact @c66bf827eab90aa07) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ce8f775e55bff10c6 : Rule (edge cec4649e2d1427457) :=
  labelled_rule cec4649e2d1427457 c506505ea77394bb5 ce5cc0bab5dce6f6c ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c29d416ec28151cf3) (by decide) (by decide)

def c5ed6845fcda9ee98 : Rule (edge c3bbb6cc86dedfcbd) :=
  labelled_rule c3bbb6cc86dedfcbd c506505ea77394bb5 c46428607fb6dcc6f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @ce5985beb06293f5d) (by decide) (by decide)

def c685b2b67b259d68e : Rule (edge cfee6871fd5e1bd35) :=
  labelled_rule cfee6871fd5e1bd35 c506505ea77394bb5 c72f8901f38ed9d8e ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c7edc03d768f0f79f) (by decide) (by decide)

theorem cc64836a687059fd2 : Universal (edge c4403842d15b5e65f) 19 :=
  by_window ([c2ca8c4fd37b60493, c3ee14ab4b93ec772, cf9befc73190dde84] : List (Rule (edge c4403842d15b5e65f))).get 19 0 8 (by decide) (by decide)

theorem c6f37ed2664ab98e3 : Universal (edge c282c1a6d5c6784e8) 12 :=
  by_window ([c7877fbf18d47d0d2, ce99f5279346184e1] : List (Rule (edge c282c1a6d5c6784e8))).get 12 0 4 (by decide) (by decide)

def ce77f2cffa405aad0 : Rule (edge c7bf675a39b218e87) :=
  labelled_rule c7bf675a39b218e87 c506505ea77394bb5 cdfa01e4c34a62684 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c2471de5bb05eae5a) (by decide) (by decide)

theorem c7254cfb730ee18f9 : Universal (edge cf33979c40e57966b) 20 :=
  by_window ([c2bf8c1ea7bc14dde, c7de96a33ff267172] : List (Rule (edge cf33979c40e57966b))).get 20 0 10 (by decide) (by decide)

theorem c524a8785eb677746 : Universal (edge c40d3c207d68a41ed) 22 :=
  combine_pieces c40d3c207d68a41ed cd72cca997868fb26 c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @c5696d96f5815e4cd) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cc58e16a6357f78ec : Rule (edge c13c6521933b9566e) :=
  labelled_rule c13c6521933b9566e c2173d6f991883e70 c2f18028d7e7b8aa5 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 20 (by exact @c7296313d02fa6288) (by exact @c11349cb3b5fe4edd) (by decide) (by decide)

theorem c592719299a031d1e : Universal (edge c211cb74a12104ae3) 22 :=
  combine_pieces c211cb74a12104ae3 cd72cca997868fb26 c24ffee5d32aab04e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    22 9 (by exact @c5696d96f5815e4cd) (by exact @c60bb4394bdb7f8aa) (by decide) (by decide)

def cd3022455c714617a : Rule (edge c2dd5870dce388374) :=
  labelled_rule c2dd5870dce388374 c3e2bf66ed6b41059 c2f18028d7e7b8aa5 ([.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @ce785ef0f05a6bdac) (by exact @c11349cb3b5fe4edd) (by decide) (by decide)

theorem c8b5ab5f8ad273605 : Universal (edge c1311b02b427d3abf) 16 :=
  LeafCertificates.relabel c1311b02b427d3abf c5b5a8ab4d95d9a7e ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9]).get true (by decide) (by decide) (by exact @c45354c6239431db5) (by decide)

theorem cb6423b9bbf7cb713 : Universal (edge c46f934690fb181a6) 18 :=
  LeafCertificates.relabel c46f934690fb181a6 ce54a921344f0956e ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15]).get true (by decide) (by decide) (by exact @cda33626ede682eaa) (by decide)

theorem ce6db544b7b181fab : Universal (edge c09d22fa34ed285f6) 20 :=
  LeafCertificates.relabel c09d22fa34ed285f6 cd5cdddcb3881b3d1 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16]).get true (by decide) (by decide) (by exact @cfeb20d47ade9dc2c) (by decide)

theorem c1a0eb090485c7dab : Universal (edge c55e4825457383216) 21 :=
  LeafCertificates.relabel c55e4825457383216 c6d03c6083c6bb9b3 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17]).get true (by decide) (by decide) (by exact @ccb48dff5183614d4) (by decide)

theorem cfe2e30b989809b2b : Universal (edge c4dfef25b281e9c46) 20 :=
  LeafCertificates.relabel c4dfef25b281e9c46 c2f18028d7e7b8aa5 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c11349cb3b5fe4edd) (by decide)

def cd44f9b20e4416fc8 : Rule (edge c08b82138f3729a2d) :=
  labelled_rule c08b82138f3729a2d c506505ea77394bb5 ca9460d143709831c ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c6b4e951d54d64724) (by decide) (by decide)

def ca610bf53a09617e3 : Rule (edge ce761e72c79353292) :=
  labelled_rule ce761e72c79353292 c506505ea77394bb5 cbf80cbae2fc362e6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c58463fb588488f60) (by decide) (by decide)

theorem cca4d428581ce00fc : Universal (edge c2ebd5386e956ec47) 18 :=
  combine_pieces c2ebd5386e956ec47 cc322e3ad6d0a8920 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 6 (by exact @c39f5a03687ce62d9) (by exact @c834a1ebfbea65086) (by decide) (by decide)

theorem c32cba084601eedfa : Universal (edge c169d4ae8820aa8a0) 22 :=
  LeafCertificates.relabel c169d4ae8820aa8a0 cd72cca997868fb26 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get true (by decide) (by decide) (by exact @c5696d96f5815e4cd) (by decide)

noncomputable def cb893a59ae5e05e0c : PortOrder.Rule (edge ccb456574491a9811) :=
  PortOrder.labelled ccb456574491a9811 (PortOrder.four 0 16 4 0) (PortOrder.four 0 19 4 0) (PortOrder.four 0 19 20 0)
    (PortOrder.forests c506505ea77394bb5 cea775edaf19a42a3 ce7958b67b4d8b11b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 cea775edaf19a42a3 ce7958b67b4d8b11b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc9b320ce53a84cbe) (by exact @c61f5e214561d07a1) (by exact @c7227043c9b76d235))
    c015e7f8f43ad177d (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show ccb456574491a9811.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 cea775edaf19a42a3 ce7958b67b4d8b11b c506505ea77394bb5) p)) (c015e7f8f43ad177d e.1) (c015e7f8f43ad177d e.2)))=true by decide) e he))
    [(false,false), (false,true), (true,false), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cd965920f98f767b3 : Universal (edge cd67642bc2f4ac4fb) 17 :=
  LeafCertificates.relabel cd67642bc2f4ac4fb cb1257d9db8cba6c6 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15]).get true (by decide) (by decide) (by exact @cd0241721d8c9eccc) (by decide)

theorem cb28f4bdff9891104 : Universal (edge c1bbd5266966ce8aa) 19 :=
  LeafCertificates.relabel c1bbd5266966ce8aa c2d48f1dd849f2c61 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16]).get true (by decide) (by decide) (by exact @ca185a127dece8a6d) (by decide)

theorem c3e51337cc0235fca : Universal (edge cbc03659961525b4a) 20 :=
  LeafCertificates.relabel cbc03659961525b4a c5db323279c0ce1f7 ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 8, 7, 6, 9, 15, 16, 17]).get true (by decide) (by decide) (by exact @c5e201cf1e0fe23d0) (by decide)

def c1b58009603b1f4a7 : Rule (edge cc4a09b4c7c62542b) :=
  labelled_rule cc4a09b4c7c62542b c506505ea77394bb5 c9962fad3ad3a94e4 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cbed740948aa26ae2) (by decide) (by decide)

theorem c16be00a2c3604bee : Universal (edge cd4a0136b831fb0f9) 18 :=
  LeafCertificates.relabel cd4a0136b831fb0f9 c7e19e72c8d6b7248 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c4ea2f542128a7e6d) (by decide)

theorem c44c383f133e95e18 : Universal (edge c4afd27dd46e6aa5f) 18 :=
  combine_pieces c4afd27dd46e6aa5f c58f0c7f8e8ba9d4c c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3]).get
    18 6 (by exact @c5e299d77bd77c2b5) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c7cd9501fb08eb601 : Universal (edge c1b398795d1fbe0e8) 18 :=
  combine_pieces c1b398795d1fbe0e8 c58f0c7f8e8ba9d4c ce9a9fe1773e586bb ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 8 (by exact @c5e299d77bd77c2b5) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

theorem c133b11ea97fda0f2 : Universal (edge c1a7b7a9257b0c19d) 20 :=
  combine_pieces c1a7b7a9257b0c19d c58f0c7f8e8ba9d4c c21d6b4b6e2e72874 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 10 (by exact @c5e299d77bd77c2b5) (by exact @c96a43e456a0e89a4) (by decide) (by decide)

def ca8b8ac5892de569e : Rule (edge cd193b40a89c6a0da) :=
  labelled_rule cd193b40a89c6a0da cbbdc3569a45bbce0 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    19 0 (by exact @c4289164b9f4d523b) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8aa743dde267b789 : Universal (edge c234cc1e679fefaf8) 22 :=
  combine_pieces c234cc1e679fefaf8 c026b57e00e06e10d c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    22 5 (by exact @ca5c3c0db29aef0e7) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c7abf99afd279774b : Universal (edge c4a0b533c73503bb9) 22 :=
  combine_pieces c4a0b533c73503bb9 c026b57e00e06e10d c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    22 6 (by exact @ca5c3c0db29aef0e7) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

def cd3e4c31cbe5e8172 : Rule (edge cf917b28cc48a2443) :=
  labelled_rule cf917b28cc48a2443 cbcb7806265afec7f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @cd7ad415a2cb305ba) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1cef8069c005eab0 : Universal (edge c76ffbef8474ac0d4) 22 :=
  combine_pieces c76ffbef8474ac0d4 c026b57e00e06e10d c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    22 7 (by exact @ca5c3c0db29aef0e7) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem c77481f91299f0cfc : Universal (edge c569fe88afa5c720c) 22 :=
  combine_pieces c569fe88afa5c720c c026b57e00e06e10d c0ac2352b3caf5ecb ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7]).get
    22 8 (by exact @ca5c3c0db29aef0e7) (by exact @ca55cf2462b51fe6b) (by decide) (by decide)

def cdeeba2a41abac8e3 : Rule (edge cd37382d27f7bec09) :=
  labelled_rule cd37382d27f7bec09 c2bce1962b37c4ccb c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @ca718d6f2ea8f2140) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c69f1432a9e008eb5 : Universal (edge c7fc17bbaef25a4d4) 20 :=
  by_window ([c222d06a7d18447e7] : List (Rule (edge c7fc17bbaef25a4d4))).get 20 10 0 (by decide) (by decide)

theorem c475520d881f37b2f : Universal (edge c15fb30c6b13149f7) 18 :=
  combine_pieces c15fb30c6b13149f7 c58f0c7f8e8ba9d4c c5653410f4c615d03 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 7 (by exact @c5e299d77bd77c2b5) (by exact @c003a3b72ec96ef02) (by decide) (by decide)

theorem cf370b407a3c21c9d : Universal (edge cd19c1ad564c79dc9) 19 :=
  combine_pieces cd19c1ad564c79dc9 c58f0c7f8e8ba9d4c c27f045482b4c24b2 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 9 (by exact @c5e299d77bd77c2b5) (by exact @c76806c73759d4979) (by decide) (by decide)

theorem c6e90b31f71c9ce1b : Universal (edge cf8fee6e4f3304d8e) 20 :=
  combine_pieces cf8fee6e4f3304d8e c7a9291782290a791 c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @cc1ccb0f403b0d1f1) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c422827c3f81de341 : Universal (edge c6aada2f4b62327e2) 21 :=
  combine_pieces c6aada2f4b62327e2 c924a37f826f4a98c c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    21 6 (by exact @c3248f057a78b333f) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem c710896841c7b54c5 : Universal (edge c469667da853d8c7c) 21 :=
  LeafCertificates.relabel c469667da853d8c7c cee20f59a1e8eef3c ([0, 11, 10, 12, 13, 14, 6, 7, 8, 9, 1, 2, 3, 4, 5, 15, 16, 17, 18]).get false (by decide) (by decide) (by exact @c54e0adc54a4ffe28) (by decide)

theorem c8d7b6439aa2e87f8 : Universal (edge c86812624c0d35973) 25 :=
  combine_pieces c86812624c0d35973 c58f0c7f8e8ba9d4c cc75d4a35d0cdd7f6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c5e299d77bd77c2b5) (by exact @c2a80cc858f0d06cc) (by decide) (by decide)

def cd37ee22b21063206 : Rule (edge cc5a1223a49de22fe) :=
  labelled_rule cc5a1223a49de22fe c8fc51f7eb37c7936 c026b57e00e06e10d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6]).get
    7 22 (by exact @c9a42a21c55c730d0) (by exact @ca5c3c0db29aef0e7) (by decide) (by decide)

theorem c596cb34613368d3e : Universal (edge c627a3fdb6c89698e) 22 :=
  combine_pieces c627a3fdb6c89698e c51fe8eb05e5fedac c5b2e08420dea69ba ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 11 (by exact @c98208a2b1390a658) (by exact @c692e1110c6817e6b) (by decide) (by decide)

theorem cc836cad843e5e8a5 : Universal (edge cc2649f74c2364b03) 27 :=
  combine_pieces cc2649f74c2364b03 c58f0c7f8e8ba9d4c c0c45fca790d3561d ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c5e299d77bd77c2b5) (by exact @c93ef76c701161984) (by decide) (by decide)

def cbc25c6fe6a7c6f78 : Rule (edge c24b887b603b5ff42) :=
  labelled_rule c24b887b603b5ff42 c0ac2352b3caf5ecb c026b57e00e06e10d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 22 (by exact @ca55cf2462b51fe6b) (by exact @ca5c3c0db29aef0e7) (by decide) (by decide)

theorem c18ba2760930fc267 : Universal (edge c2feab9bcf5ce43b7) 29 :=
  combine_pieces c2feab9bcf5ce43b7 c58f0c7f8e8ba9d4c c8d09f03e8ac59138 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 10]).get
    18 19 (by exact @c5e299d77bd77c2b5) (by exact @cca6c97a382befc21) (by decide) (by decide)

def c99989f7f66099c68 : Rule (edge c00b43830dfb82147) :=
  labelled_rule c00b43830dfb82147 c24ffee5d32aab04e c026b57e00e06e10d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    9 22 (by exact @c60bb4394bdb7f8aa) (by exact @ca5c3c0db29aef0e7) (by decide) (by decide)

theorem c1893b2d4b3be0f6e : Universal (edge cc4f8a2abb3d2663a) 19 :=
  combine_pieces cc4f8a2abb3d2663a c58f0c7f8e8ba9d4c c65e7cadb0bbe655b ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    18 9 (by exact @c5e299d77bd77c2b5) (by exact @c1efcd1d7c2819c67) (by decide) (by decide)

theorem c9bbc96edbebb3b03 : Universal (edge c1f4aafff78e7263d) 20 :=
  combine_pieces c1f4aafff78e7263d cef31a262803bc45e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    20 6 (by exact @c6516b1d9558cea93) (by exact @c066a270a282d42d0) (by decide) (by decide)

theorem ca980f534773d5b33 : Universal (edge c6a6bf7f2463f7b30) 20 :=
  combine_pieces c6a6bf7f2463f7b30 c4289e8a2b784355e c39922b1b82fd3bdd ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    20 6 (by exact @c4f9196682602122a) (by exact @c066a270a282d42d0) (by decide) (by decide)

def c4fdc608494402e73 : Rule (edge c186516f17d939b5e) :=
  labelled_rule c186516f17d939b5e cc946a15498abf7ef c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    21 0 (by exact @c05deaea857915871) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c59f46ca758f85165 : Universal (edge ca60c659e9849914a) 25 :=
  combine_pieces ca60c659e9849914a c58f0c7f8e8ba9d4c cc30a472019852026 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c5e299d77bd77c2b5) (by exact @cd72cbd08216746e5) (by decide) (by decide)

theorem c5022d89c3c8ba27a : Universal (edge c2d63f2bdc0fb6c91) 22 :=
  combine_pieces c2d63f2bdc0fb6c91 c026b57e00e06e10d c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    22 1 (by exact @ca5c3c0db29aef0e7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c71513eb713d8f499 : Universal (edge c6b22dfd4a4b9e1c8) 27 :=
  combine_pieces c6b22dfd4a4b9e1c8 c58f0c7f8e8ba9d4c ca2bb61f200a52868 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9]).get
    18 17 (by exact @c5e299d77bd77c2b5) (by exact @c78fb8be97969d509) (by decide) (by decide)

theorem c8c75a1ed4031cf53 : Universal (edge c0e9467b64dcf1c28) 20 :=
  LeafCertificates.relabel c0e9467b64dcf1c28 c9cabb513db3437f1 ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6, 11, 12]).get false (by decide) (by decide) (by exact @c53db589d628dc4bf) (by decide)

theorem c4759531aa03151a6 : Universal (edge cf42aa53c70e9d289) 25 :=
  combine_pieces cf42aa53c70e9d289 c58f0c7f8e8ba9d4c cdac106a72b4a8fbf ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8]).get
    18 15 (by exact @c5e299d77bd77c2b5) (by exact @ccadd728ca4a1a513) (by decide) (by decide)

theorem cc024f6fe9254fd19 : Universal (edge cd7a25087e3206c45) 22 :=
  combine_pieces cd7a25087e3206c45 c026b57e00e06e10d c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    22 2 (by exact @ca5c3c0db29aef0e7) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cf70659eac22eb77c : Universal (edge c759065322d3fd421) 20 :=
  LeafCertificates.relabel c759065322d3fd421 ccd10b8e0e5131400 ([1, 0, 7, 8, 9, 10, 2, 3, 4, 5, 6, 11, 12, 13]).get false (by decide) (by decide) (by exact @c6818ec0135df508f) (by decide)

def cae7b5f822b1b316b : Rule (edge c80e87acb9c469893) :=
  labelled_rule c80e87acb9c469893 c506505ea77394bb5 cdef22443f41d6997 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @c205581d3c6dad660) (by decide) (by decide)

theorem cc0f35bbb22049b17 : Universal (edge c9f7c3f5db2db3640) 15 :=
  combine_pieces c9f7c3f5db2db3640 c984fbe2bdbb875da c1fbf6d32ad0cb882 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1]).get
    15 2 (by exact @c49165c70851ff5e1) (by exact @cb9ea8b28f7e03af2) (by decide) (by decide)

theorem c56b71e38c84dc276 : Universal (edge c835df8c07995bd53) 16 :=
  combine_pieces c835df8c07995bd53 c984fbe2bdbb875da c3e2c7fa60d5aaeb4 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3]).get
    15 6 (by exact @c49165c70851ff5e1) (by exact @c446cc96bbc4b7064) (by decide) (by decide)

theorem c9553c12924ff6ce4 : Universal (edge c4515c9fa60585d4d) 18 :=
  combine_pieces c4515c9fa60585d4d c984fbe2bdbb875da ce9a9fe1773e586bb ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 1, .inr 2, .inr 3, .inr 4]).get
    15 8 (by exact @c49165c70851ff5e1) (by exact @ce3ccd51c0f0b29af) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

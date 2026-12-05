import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x01
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x01
import Sumner_SingleLayer04x02

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem c41ceccecc07791b5 : Universal (edge ce097acd6d3a21f6e) 26 := by
  intro V _ R law room; exact single ca5f3dde172f060c4 R law (by change 26≤_; omega)

noncomputable def c57391016856e8935 : PortOrder.Rule (edge c5e41758cdbbb02cc) :=
  PortOrder.labelled c5e41758cdbbb02cc (PortOrder.four 0 4 11 0) (PortOrder.four 0 4 14 0) (PortOrder.four 0 15 14 0)
    (PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1f0dc34c0a234bda c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c4038fb9b25c265fd c1f0dc34c0a234bda c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @cc08c759421f57f75) (by exact @cf6b77e123f5ca4ff) (by exact @c7227043c9b76d235))
    c76a13f10df8aed35 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c5e41758cdbbb02cc.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c4038fb9b25c265fd c1f0dc34c0a234bda c506505ea77394bb5) p)) (c76a13f10df8aed35 e.1) (c76a13f10df8aed35 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c3a973ffd20a92b20 : Universal (edge cb1451f0a81097b61) 16 :=
  combine_pieces cb1451f0a81097b61 cce21ac009cc76aae c6908af8c87dfe9b6 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    16 4 (by exact @c87d4e910a7e02b85) (by exact @cad6b16d14ebaaee9) (by decide) (by decide)

theorem c23e79d009da722ba : Universal (edge c38ac9ada6cfaa718) 19 :=
  combine_pieces c38ac9ada6cfaa718 c7efec8037d4d31f8 cc841fc8549029d44 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 9 (by exact @c734d0b6cc137ca9f) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem ca5112303a07c4f3c : Universal (edge cce8d334436959708) 20 :=
  combine_pieces cce8d334436959708 c56dc5df85b14aa31 cc841fc8549029d44 ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    20 9 (by exact @c5b6379aec0c8a0b3) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem ca6bbfcdc3390f9fb : Universal (edge cd94c677547bf88b8) 42 :=
  by_window ([c85107eacb2cf7e2c, cbe05c903830ba1b1] : List (Rule (edge cd94c677547bf88b8))).get 42 0 20 (by decide) (by decide)

theorem s0r0t0 : Universal (PendantPivot.Growth (edge c6e3aef26e7d01523) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c6e3aef26e7d01523 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c418be3d45fb6471c) (by decide)

def caec352d0482d3e75 : Rule (edge cb56c97521c119048) :=
  labelled_rule cb56c97521c119048 c1594396d645a5470 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c776315cc33786b65) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c18ce3bed052b526c : Rule (edge c85f7018ad45943f6) :=
  labelled_rule c85f7018ad45943f6 c8b066a1412998bc1 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c0712467240e6c80d) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c793eba6ac00e2739 : Rule (edge c91080fc8515bc4d8) :=
  labelled_rule c91080fc8515bc4d8 c08147e481ab02a77 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c6115dfb5209c7d67) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c334797e0c8704409 : Rule (edge c6c15d6f3dc24d823) :=
  labelled_rule c6c15d6f3dc24d823 ceca19891099f8e61 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c6b011afad7c89148) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cae37152c977d5cf2 : Rule (edge c6c15d6f3dc24d823) :=
  labelled_rule c6c15d6f3dc24d823 c506505ea77394bb5 cbb73801e23c6d113 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c7e731ce331ed3f97) (by decide) (by decide)

theorem cd7b89fe81f6a6029 : Universal (edge ccb6adbe6b00089ca) 21 :=
  combine_pieces ccb6adbe6b00089ca c99b0d7f110269003 cc841fc8549029d44 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 9 (by exact @cf6a93979d73da06b) (by exact @cf09d72626eac73c7) (by decide) (by decide)

theorem c325269de1126c74b : Universal (edge c68e07e72e91afa78) 27 :=
  combine_pieces c68e07e72e91afa78 c317ad1db70535181 c64c3b569669177af ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    18 16 (by exact @c980f4f10a108b4b6) (by exact @ce0210bc8b73c4767) (by decide) (by decide)

def cf7658067f6259ea7 : Rule (edge c69fb38d1ea3da110) :=
  labelled_rule c69fb38d1ea3da110 c45ed36c5632d92ae c4781a4657d72e7b6 ([.inr (.inl 0), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 1 (by exact @c19b8117560ea3f80) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def cf1e2aeee56bee129 : Rule (edge ca7d7b5c7de5c48df) :=
  labelled_rule ca7d7b5c7de5c48df c45ed36c5632d92ae ced185cbadceea35b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 20 (by exact @c19b8117560ea3f80) (by exact @ca23a9b4b51ea91c3) (by decide) (by decide)

def c6814e6b9241517f9 : Rule (edge cae54b5c3108f6363) :=
  labelled_rule cae54b5c3108f6363 c4c012bb9c90f9aa0 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @ce620f9284d7db4f3) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c8ea088a80d1d0eb3 : Rule (edge c83a0c51bf1afa694) :=
  labelled_rule c83a0c51bf1afa694 c2159230845705c80 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ce131e8699d4a1738) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5ab12c9ec91cce0d : Rule (edge c3b86caad46a1a2ca) :=
  labelled_rule c3b86caad46a1a2ca cd7b9afacf45b5e68 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cc30850bad93caf3a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cde5fcf0b37f16250 : Rule (edge cb003bf7cb1710f54) :=
  labelled_rule cb003bf7cb1710f54 cc25506da10d87829 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c845796b0753bf143) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c29595e2f5f86d0d9 : Rule (edge cb003bf7cb1710f54) :=
  labelled_rule cb003bf7cb1710f54 c506505ea77394bb5 c7e872d89147511d7 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c0f292b18659013c8) (by decide) (by decide)

theorem c915f7962654f40ad : Universal (edge c9c4d29da06de647b) 19 :=
  by_window ([cd53c7232b7cfecec, cc22b48fa849405a0] : List (Rule (edge c9c4d29da06de647b))).get 19 7 2 (by decide) (by decide)

theorem c4ea2f542128a7e6d : Universal (edge c7e19e72c8d6b7248) 18 :=
  by_window ([c9a736b8fb46bc3ea, cbfe0982aaed9212f] : List (Rule (edge c7e19e72c8d6b7248))).get 18 7 1 (by decide) (by decide)

def c7460a612726e4745 : Rule (edge c9fa57db209e5a1d9) :=
  labelled_rule c9fa57db209e5a1d9 c50c16b565e113b83 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c8cd0542d290bf001) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5474977d406c19b9 : Rule (edge c741624b7f30f64c0) :=
  labelled_rule c741624b7f30f64c0 c5fb484f6c11eef7f c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @cf73330c17013dcf5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c7aaaccc81e9768c0 : Rule (edge c8105f191ed34f140) :=
  labelled_rule c8105f191ed34f140 c9fddb2ed5ae59bf6 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @c1963413cd40f5b0f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c32fc36d54873c6be : Rule (edge c8105f191ed34f140) :=
  labelled_rule c8105f191ed34f140 c506505ea77394bb5 cb4e304c4ac34ed8a ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c2991557437f143a2) (by decide) (by decide)

def c8812c453dd736c59 : Rule (edge c79a0ae21c31226f9) :=
  labelled_rule c79a0ae21c31226f9 cec7f4811759adfc6 c506505ea77394bb5 ([.inl 0, .inl 1, .inr (.inr ()), .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c3cb90763edc09d20) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c34eb49b0ff980669 : Rule (edge c79a0ae21c31226f9) :=
  labelled_rule c79a0ae21c31226f9 c506505ea77394bb5 c0a9822e3b09216f6 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c8d4a77f509d7d0f6) (by decide) (by decide)

theorem c0db4682da4ede2c4 : Universal (edge ca525f22b3d81e717) 13 :=
  ScoreSeed.by_scores ([c9fbdf25531efdc3d, c2b5bcfad4039ad50, c0dfbfcd8a16a8ab5] : List (Rule (edge ca525f22b3d81e717))).get 13 6 8 (by decide) c3536b8198a74100f

def cf20260c63a89acce : Rule (edge cf7edc1843306be7c) :=
  labelled_rule cf7edc1843306be7c c20be74cd0b2a2066 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 3 (by exact @cab5d5cf72e2ebf6f) (by exact @c23283b870e88006f) (by decide) (by decide)

def c21806a9e3c3674c7 : Rule (edge c6feb1fcea8047560) :=
  labelled_rule c6feb1fcea8047560 c20be74cd0b2a2066 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 2 (by exact @cab5d5cf72e2ebf6f) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cae0d90df41d43aa4 : Rule (edge cdc41437be20fe2d7) :=
  labelled_rule cdc41437be20fe2d7 c20be74cd0b2a2066 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @cab5d5cf72e2ebf6f) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ccafbe1d982c415c7 : Rule (edge c349a66d0597c48d6) :=
  labelled_rule c349a66d0597c48d6 c506505ea77394bb5 c0d044d4fd2b0edae ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c4231bf11688d8e54) (by decide) (by decide)

def c5426808eb7f57292 : Rule (edge cb4d6adc9895b9434) :=
  labelled_rule cb4d6adc9895b9434 c7fedc8527e844fc4 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 3 (by exact @c9046e37ee29fce0a) (by exact @c23283b870e88006f) (by decide) (by decide)

def c9e74f26d87104155 : Rule (edge cf8c8cf4915297799) :=
  labelled_rule cf8c8cf4915297799 c7fedc8527e844fc4 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    15 2 (by exact @c9046e37ee29fce0a) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cbec957c071cc3e6f : Universal (edge cd3cc3c8f048c8915) 12 :=
  combine_pieces cd3cc3c8f048c8915 c7823784e1169c963 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    12 2 (by exact @c2e2bafb58e7e5a3c) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cdeb3e97f7f749807 : Rule (edge cb8322177a4624ee2) :=
  labelled_rule cb8322177a4624ee2 cc1d9c0afc95281a8 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inr (.inl 1), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 2 (by exact @c057beee9cdf44614) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c10d1c36cf5d853f7 : Rule (edge c4e384232a32b601b) :=
  labelled_rule c4e384232a32b601b cc1d9c0afc95281a8 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    18 1 (by exact @c057beee9cdf44614) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c303fc9f00b3a7f8a : Universal (edge cde454d70ebc04b58) 14 :=
  ScoreSeed.by_scores ([c70d7803bd735ceec, c17218a6dfe7c1105, c728ce644fe53289b] : List (Rule (edge cde454d70ebc04b58))).get 14 6 7 (by decide) c54943d67319e23a3

def cd655a3265a9203f9 : Rule (edge c7d3857fcdc4f97c9) :=
  labelled_rule c7d3857fcdc4f97c9 c2f996e5041692638 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    14 1 (by exact @c3bbb6dd0cf335b0a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def ce97694c23209ded4 : Rule (edge c67d9cdfeeb78e07d) :=
  labelled_rule c67d9cdfeeb78e07d cb462b7bb59309abe c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inr (.inl 0), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 1 (by exact @cfcc960da1598b981) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c19c9b563bf857b60 : Rule (edge c7440a67a44f0f4ef) :=
  labelled_rule c7440a67a44f0f4ef cb462b7bb59309abe c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inr (.inr ()), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    11 0 (by exact @cfcc960da1598b981) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb52bf98efd811d15 : Universal (edge c76c3391bcc278365) 21 :=
  combine_pieces c76c3391bcc278365 cc83048980265dbeb c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    21 2 (by exact @c7336a69d58639502) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def c37bc2f13f9a88987 : Rule (edge c0c10ec930310bd15) :=
  labelled_rule c0c10ec930310bd15 c333a878e83ea8d96 c636094ce3a9e4416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c039342c9ae36f605) (by decide) (by decide)

def ceb9e16783e3bf577 : Rule (edge cc4877d664b7dfc66) :=
  labelled_rule cc4877d664b7dfc66 c318e866e782d32cc c636094ce3a9e4416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @c039342c9ae36f605) (by decide) (by decide)

def c661b1655e7025b6a : Rule (edge c289115be5e124671) :=
  labelled_rule c289115be5e124671 c4781a4657d72e7b6 c636094ce3a9e4416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c039342c9ae36f605) (by decide) (by decide)

def cb51c5cd0edd910b7 : Rule (edge cc2e8579b4ba3efb7) :=
  labelled_rule cc2e8579b4ba3efb7 c506505ea77394bb5 c636094ce3a9e4416 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c039342c9ae36f605) (by decide) (by decide)

def c3c4d24612b041ab8 : Rule (edge c63a9731752924cca) :=
  labelled_rule c63a9731752924cca c333a878e83ea8d96 ccca13c0ab7e0ff95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cbfec1f7e27e018e4) (by decide) (by decide)

def c7d17a301cc6bf0eb : Rule (edge c0970c9a083b932bc) :=
  labelled_rule c0970c9a083b932bc c3fb04d46f50b50d4 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c83842163bb99d4fa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c15e65e8e73a4da22 : Rule (edge c0970c9a083b932bc) :=
  labelled_rule c0970c9a083b932bc c318e866e782d32cc ccca13c0ab7e0ff95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cbfec1f7e27e018e4) (by decide) (by decide)

def cc8e1eff33117efa3 : Rule (edge c237c5c429f5d6b3f) :=
  labelled_rule c237c5c429f5d6b3f c4781a4657d72e7b6 ccca13c0ab7e0ff95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @cbfec1f7e27e018e4) (by decide) (by decide)

def c9583abedf13dd7bd : Rule (edge cfa5a357789f8d892) :=
  labelled_rule cfa5a357789f8d892 c506505ea77394bb5 ccca13c0ab7e0ff95 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cbfec1f7e27e018e4) (by decide) (by decide)

def cec1151bed8a99785 : Rule (edge c63a9731752924cca) :=
  labelled_rule c63a9731752924cca c39922b1b82fd3bdd c894ea207cd9d4cf6 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 15 (by exact @c066a270a282d42d0) (by exact @c3a51ff59630460ff) (by decide) (by decide)

def cb7cdcf5917720740 : Rule (edge cd6291b305deb0ff4) :=
  labelled_rule cd6291b305deb0ff4 c275299acbc8615bb c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @c8dc92c49049842aa) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca72bd30b5956fd96 : Rule (edge cd6291b305deb0ff4) :=
  labelled_rule cd6291b305deb0ff4 c333a878e83ea8d96 c8b325fe6066ad096 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c48ba1fce273d2108) (by decide) (by decide)

def c1a8d2dd84bfd388f : Rule (edge cadbfcb15cdaf4be4) :=
  labelled_rule cadbfcb15cdaf4be4 c5f167e4705e0b19b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c400897bb601ac318) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1a6a3861a138aedc : Rule (edge cadbfcb15cdaf4be4) :=
  labelled_rule cadbfcb15cdaf4be4 c318e866e782d32cc c8b325fe6066ad096 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inl 1, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c48ba1fce273d2108) (by decide) (by decide)

def ce3bc32333138bcd8 : Rule (edge cc0bb463999ecb45a) :=
  labelled_rule cc0bb463999ecb45a c4781a4657d72e7b6 c8b325fe6066ad096 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c48ba1fce273d2108) (by decide) (by decide)

def c15c5549ab377f5d2 : Rule (edge c44e7b850c17ea16c) :=
  labelled_rule c44e7b850c17ea16c c506505ea77394bb5 c8b325fe6066ad096 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c48ba1fce273d2108) (by decide) (by decide)

def c2888df03a6bc70d5 : Rule (edge cd6291b305deb0ff4) :=
  labelled_rule cd6291b305deb0ff4 c39922b1b82fd3bdd cb2ba1b9d044c8610 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 17 (by exact @c066a270a282d42d0) (by exact @c372bef41912f84d8) (by decide) (by decide)

theorem c922e4977b9245eec : Universal (edge ce1e7bd076606f2f2) 16 :=
  by_window ([c3310e8ca1ae813d1, c01a000e291042c71] : List (Rule (edge ce1e7bd076606f2f2))).get 16 8 0 (by decide) (by decide)

def cd7c04a0d1f601049 : Rule (edge ce751b71358eb1230) :=
  labelled_rule ce751b71358eb1230 c522ff4aa18278f66 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c27cf2fadd24e0a00) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cbfd68f3c10e90917 : Rule (edge c203dcdafc44b9997) :=
  labelled_rule c203dcdafc44b9997 c8696a518f4133b5c c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c9e096ccb74bb9c9f) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6362b80154c65032 : Rule (edge c10f6ce0147858200) :=
  labelled_rule c10f6ce0147858200 c39922b1b82fd3bdd cf49b37f660e579a3 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11)]).get
    6 14 (by exact @c066a270a282d42d0) (by exact @c14f85fd85f6c9e85) (by decide) (by decide)

theorem c8889816b8a8a1394 : Universal (edge cbd3cc5fd6c3e5a35) 18 :=
  by_window ([c3e70a0524bd91f64, cffd8fe5f01150592, cf29bf081ef1d5005] : List (Rule (edge cbd3cc5fd6c3e5a35))).get 18 0 9 (by decide) (by decide)

def ca12195ea509c8178 : Rule (edge c8cc37b33615591f9) :=
  labelled_rule c8cc37b33615591f9 ce4cfb93551655ac1 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c211b08fd99f6ba68) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c5c80531d978b32e1 : Rule (edge ccf360c4611c0d2b6) :=
  labelled_rule ccf360c4611c0d2b6 c137733599a5b6124 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c3474f7796f092e27) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cc8cc68b86f7fd88c : Rule (edge c19fc96e0029a3c04) :=
  labelled_rule c19fc96e0029a3c04 ccae657531de3dc28 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    15 0 (by exact @c6f6f807cf1154c26) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c470218a27c67068d : Rule (edge c19fc96e0029a3c04) :=
  labelled_rule c19fc96e0029a3c04 c4781a4657d72e7b6 cdab1508a9ae21860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inl 0, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    1 15 (by exact @cd06fbaed28e3fe49) (by exact @cc5a106a766f9c41a) (by decide) (by decide)

def cfdb54dce81b67dff : Rule (edge ca31b558eacfa46cb) :=
  labelled_rule ca31b558eacfa46cb cf8371569c45229c8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c53a85d9362c2196a) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cfbc07f7ebdf856ea : Rule (edge ca31b558eacfa46cb) :=
  labelled_rule ca31b558eacfa46cb c506505ea77394bb5 cdab1508a9ae21860 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @cc5a106a766f9c41a) (by decide) (by decide)

theorem c6aed8eb26096badf : Universal (edge c942545790093457b) 12 :=
  combine_pieces c942545790093457b cb30a555c220f1a6a c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr 0]).get
    12 1 (by exact @c2fe7a649688823d6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c30ad7bb7d75945f5 : Rule (edge c52965a2face6450a) :=
  labelled_rule c52965a2face6450a c39922b1b82fd3bdd c9a80b73c093d971d ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 11), .inr (.inl 12)]).get
    6 16 (by exact @c066a270a282d42d0) (by exact @cad4ad9db15f261b9) (by decide) (by decide)

def c22feaed248e6024c : Rule (edge cd2168987b331593a) :=
  labelled_rule cd2168987b331593a c506505ea77394bb5 ce8d6ecdbb0f84d3f ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c879a72a007ccf1db) (by decide) (by decide)

def cb4fd537a541921f9 : Rule (edge caa0d6ba91a31817d) :=
  labelled_rule caa0d6ba91a31817d c333a878e83ea8d96 c85529dd509aca530 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @c5fd45b904b3c2c53) (by decide) (by decide)

theorem cc24390ce309d60d4 : Universal (edge cf928ea669e1068fe) 12 :=
  by_window ([cfb19a972485820f4, c5dda5c98c46d6e17] : List (Rule (edge cf928ea669e1068fe))).get 12 0 6 (by decide) (by decide)

def c148ec7403f9c1494 : Rule (edge ccf5e0d26e91e1cc5) :=
  labelled_rule ccf5e0d26e91e1cc5 c3e2c7fa60d5aaeb4 ce8d6ecdbb0f84d3f ([.inl 0, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 1, .inl 2, .inl 3]).get
    6 13 (by exact @c446cc96bbc4b7064) (by exact @c879a72a007ccf1db) (by decide) (by decide)

def ca263001629c15e70 : Rule (edge c2658c7c529017485) :=
  labelled_rule c2658c7c529017485 ce129fb70b128ad66 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr (.inr ()), .inl 9, .inl 10]).get
    16 0 (by exact @c035e7b95d1186b82) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c0365152d3c6d6119 : Rule (edge c9cf4c5c71e9cc0c3) :=
  labelled_rule c9cf4c5c71e9cc0c3 c4038fb9b25c265fd c9f5fa34bf5839164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 14 (by exact @cc08c759421f57f75) (by exact @c62c7930e30daab3f) (by decide) (by decide)

def cd5fbe037fb1e4fe0 : Rule (edge ca39c7470f3ce2bcb) :=
  labelled_rule ca39c7470f3ce2bcb c333a878e83ea8d96 c9f5fa34bf5839164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 14 (by exact @c23283b870e88006f) (by exact @c62c7930e30daab3f) (by decide) (by decide)

def c51d894335573a6b7 : Rule (edge c7188d0d1ee60f961) :=
  labelled_rule c7188d0d1ee60f961 c318e866e782d32cc c9f5fa34bf5839164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @c62c7930e30daab3f) (by decide) (by decide)

def c373e42a78d8cd82a : Rule (edge cce68eaa859e5a545) :=
  labelled_rule cce68eaa859e5a545 c4781a4657d72e7b6 c9f5fa34bf5839164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    1 14 (by exact @cd06fbaed28e3fe49) (by exact @c62c7930e30daab3f) (by decide) (by decide)

def c29cdfa37cb7f0b63 : Rule (edge ced97795a3f6dc122) :=
  labelled_rule ced97795a3f6dc122 c506505ea77394bb5 c9f5fa34bf5839164 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c62c7930e30daab3f) (by decide) (by decide)

def c70d467352d16e720 : Rule (edge c886d85d2415a2ab5) :=
  labelled_rule c886d85d2415a2ab5 c4038fb9b25c265fd cb2c7a26d27a44692 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @c2acb676d4a8d0b3c) (by decide) (by decide)

def cbb7b89634661263c : Rule (edge cff13203c316e7799) :=
  labelled_rule cff13203c316e7799 c60adc17db0d71491 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c957078d2c7798ca5) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c3d956a0969139ae9 : Rule (edge cff13203c316e7799) :=
  labelled_rule cff13203c316e7799 c333a878e83ea8d96 cb2c7a26d27a44692 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c2acb676d4a8d0b3c) (by decide) (by decide)

def c3d8e5b4ca6820cb6 : Rule (edge cd72d28e52a20aaab) :=
  labelled_rule cd72d28e52a20aaab c318e866e782d32cc cb2c7a26d27a44692 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @c2acb676d4a8d0b3c) (by decide) (by decide)

def ced4e873d552e258d : Rule (edge c5d714b0abc185f45) :=
  labelled_rule c5d714b0abc185f45 c4781a4657d72e7b6 cb2c7a26d27a44692 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @c2acb676d4a8d0b3c) (by decide) (by decide)

def c96354e63a90679d8 : Rule (edge c26e0f4fdc17675c5) :=
  labelled_rule c26e0f4fdc17675c5 c506505ea77394bb5 cb2c7a26d27a44692 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @c2acb676d4a8d0b3c) (by decide) (by decide)

def cacdc5df35cc6c4ed : Rule (edge cbd70fbecee764dce) :=
  labelled_rule cbd70fbecee764dce ca1c1631f3beaebf6 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    20 0 (by exact @cfcba538278eff26c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cde42b3ef55489ba2 : Rule (edge cbd70fbecee764dce) :=
  labelled_rule cbd70fbecee764dce c4038fb9b25c265fd c361dcbc5bd92fc78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c21dc64543130728f) (by decide) (by decide)

def cb8c5124ddcec9c5a : Rule (edge c812c23afef90f804) :=
  labelled_rule c812c23afef90f804 c4fec9b8800f4482a c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @cba956faeeda3fe3b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c6b7b4532350a4979 : Rule (edge c812c23afef90f804) :=
  labelled_rule c812c23afef90f804 c333a878e83ea8d96 c361dcbc5bd92fc78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c21dc64543130728f) (by decide) (by decide)

def c502a82273ec9f1c7 : Rule (edge c53340658fbe95e10) :=
  labelled_rule c53340658fbe95e10 c318e866e782d32cc c361dcbc5bd92fc78 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    2 18 (by exact @cdc2b1b079392c4a9) (by exact @c21dc64543130728f) (by decide) (by decide)

theorem cbc689e3e868d22a2 : Universal (edge ca066344dd7afdbb9) 22 :=
  by_window ([cb5ea9fff641b6223, c627753aa8e6713d0] : List (Rule (edge ca066344dd7afdbb9))).get 22 6 5 (by decide) (by decide)

theorem c00d6a6e83c760d01 : Universal (edge c7b47a90e20921d81) 14 :=
  by_window ([c0b4e8d1fc2fe8e1b, c6c675ad4ba258ca5, c8c20981e1b249097] : List (Rule (edge c7b47a90e20921d81))).get 14 0 7 (by decide) (by decide)

def c367090cb348fd0a6 : Rule (edge cc53918ef55ab3b09) :=
  labelled_rule cc53918ef55ab3b09 c4038fb9b25c265fd c9a1707bb7ba8da92 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    4 13 (by exact @cc08c759421f57f75) (by exact @ce424a00eac80a0d8) (by decide) (by decide)

def c0f219ec9982b847e : Rule (edge cc53918ef55ab3b09) :=
  labelled_rule cc53918ef55ab3b09 cfa0724d06817c548 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @ce90c5e9f4faf0572) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c8c31fb76b2633472 : Universal (edge c8cf54b66a1011bd3) 16 :=
  LeafCertificates.relabel c8cf54b66a1011bd3 ce129fb70b128ad66 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c035e7b95d1186b82) (by decide)

def c4eda1f947ec3279c : Rule (edge c9da612cf2d1daec7) :=
  labelled_rule c9da612cf2d1daec7 c1d1effd1b432fa4b c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8]).get
    12 3 (by exact @ceae9ba750c21a160) (by exact @c23283b870e88006f) (by decide) (by decide)

def cfa7e538ee06fcd54 : Rule (edge ca389349b30294eab) :=
  labelled_rule ca389349b30294eab c37cde93e95156b8b c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @c868fe6fff0940fd1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c395b96ce7728af97 : Rule (edge ca389349b30294eab) :=
  labelled_rule ca389349b30294eab c4ad3ceaeecda0f46 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10]).get
    14 3 (by exact @c75cabb77331814a5) (by exact @c23283b870e88006f) (by decide) (by decide)

def cf44e496940661b5f : Rule (edge ca389349b30294eab) :=
  labelled_rule ca389349b30294eab c4038fb9b25c265fd cd4dae1ecd8907fe3 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    4 12 (by exact @cc08c759421f57f75) (by exact @cb087b620fdffbbca) (by decide) (by decide)

def c80659ce89676b722 : Rule (edge c50f14999308e8f3d) :=
  labelled_rule c50f14999308e8f3d c3143ddff4c3e2a86 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9]).get
    13 3 (by exact @ccc9200e37c6812a8) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cd9c800cd95976313 : Universal (edge c423a3229a65ed782) 17 :=
  ScoreSeed.by_scores ([cf47b42a52575936c, c76363acd5f5a3a75, c6cb3e9d83ef5663f, cd78fab0f68ea5343, c13737f1286001973] : List (Rule (edge c423a3229a65ed782))).get 17 8 10 (by decide) (PortOrder.turn_middle (D:=edge c423a3229a65ed782) (E:=edge c4cca2f11702f7fb8) (by decide) c726cca577cbf0be1 (by decide))

def caa7f84282ec20e22 : Rule (edge c23fa343234a586ef) :=
  labelled_rule c23fa343234a586ef c9a985f0b338ffb2f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    18 0 (by exact @c9feb9e21ab210439) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cb1c00572978f44a3 : Rule (edge c63b63f5114f0fa76) :=
  labelled_rule c63b63f5114f0fa76 c866c80b9f662b91d c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    17 0 (by exact @c37410c6ae1536bbb) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf69556fd17121f1a : Rule (edge c37278ff69f9b991e) :=
  labelled_rule c37278ff69f9b991e c58dae30984531999 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr (.inl 3)]).get
    11 4 (by exact @c61d7d59938191a39) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c9427db77efdf86d0 : Rule (edge c5d7999ce820b82ae) :=
  labelled_rule c5d7999ce820b82ae c506505ea77394bb5 c38483c55391eeabe ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c69cb0989800dc62b) (by decide) (by decide)

def c3d269cd0c2c3692d : Rule (edge c801034137f2e54f9) :=
  labelled_rule c801034137f2e54f9 c4038fb9b25c265fd c3b5b048301c48265 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8)]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @c0f78af2346bf49ec) (by decide) (by decide)

theorem cd2c097a1a48efac5 : Universal (edge c4f762079b1201e1a) 17 :=
  combine_pieces c4f762079b1201e1a c38483c55391eeabe c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    17 1 (by exact @c69cb0989800dc62b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cd77a207e0f93bd5b : Universal (edge cba7d8caebe43f1ac) 17 :=
  combine_pieces cba7d8caebe43f1ac c38483c55391eeabe c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    17 2 (by exact @c69cb0989800dc62b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cb184c02ab1ba6688 : Universal (edge c35f97462aca5ec36) 17 :=
  combine_pieces c35f97462aca5ec36 c38483c55391eeabe c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    17 3 (by exact @c69cb0989800dc62b) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cadf8c2bdda2b8cc0 : Universal (edge cd5c54a0c1a92611b) 17 :=
  combine_pieces cd5c54a0c1a92611b c38483c55391eeabe c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    17 4 (by exact @c69cb0989800dc62b) (by exact @cc08c759421f57f75) (by decide) (by decide)

def c43c9c5071413f126 : Rule (edge c136b05e4d1941a96) :=
  labelled_rule c136b05e4d1941a96 c4038fb9b25c265fd c387dbd8ff20cc771 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inl 3, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    4 16 (by exact @cc08c759421f57f75) (by exact @cade53b184c0e76b4) (by decide) (by decide)

def c426105b85593b932 : Rule (edge cb6675d776e2fcb75) :=
  labelled_rule cb6675d776e2fcb75 c333a878e83ea8d96 c387dbd8ff20cc771 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inl 2, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @cade53b184c0e76b4) (by decide) (by decide)

def c5904a91494c0abb5 : Rule (edge c62d073e62b193a3f) :=
  labelled_rule c62d073e62b193a3f c318e866e782d32cc c387dbd8ff20cc771 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inl 1, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    2 16 (by exact @cdc2b1b079392c4a9) (by exact @cade53b184c0e76b4) (by decide) (by decide)

def c2285c38f90b090c0 : Rule (edge c4f0a0029d13d2941) :=
  labelled_rule c4f0a0029d13d2941 c4781a4657d72e7b6 c387dbd8ff20cc771 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inl 0, .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    1 16 (by exact @cd06fbaed28e3fe49) (by exact @cade53b184c0e76b4) (by decide) (by decide)

def c907c155ed0331d19 : Rule (edge c5b6959940f20ea2a) :=
  labelled_rule c5b6959940f20ea2a c5b79eab7a3856bc0 c506505ea77394bb5 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inl 8, .inl 9, .inl 10]).get
    12 0 (by exact @cad0164360c951862) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c06e66912868e7dff : Universal (edge c19ab7cca51f5f967) 12 :=
  by_window ([c2db23ff66324b140, c339d7dffb89ba8ad] : List (Rule (edge c19ab7cca51f5f967))).get 12 0 6 (by decide) (by decide)

theorem cc4125a6b63d93856 : Universal (edge c6860f8350ac80750) 14 :=
  combine_pieces c6860f8350ac80750 c7a7bf7b7374a490c c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    14 1 (by exact @c6320a3260da354b7) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c55ea6ce60f07e835 : Universal (edge c47e7e6b9e78a3212) 11 :=
  combine_pieces c47e7e6b9e78a3212 c4ad08aa3b57b5015 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    11 1 (by exact @c9cb298485048d3cb) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c02b88fb984087818 : Universal (edge cf5ef1201280c0277) 17 :=
  ScoreSeed.by_scores ([c39f181ba0c5d5105, c0d6dc0aaff419d59, c3f4e89a9ac291431] : List (Rule (edge cf5ef1201280c0277))).get 17 7 9 (by decide) (PortOrder.turn_middle (D:=edge cf5ef1201280c0277) (E:=edge cbe8ee2b5d3fed579) (by decide) cd1f4c3b1ff046445 (by decide))

theorem c32d11d2135dfb9e6 : Universal (edge c33d5904af6eb907f) 15 :=
  combine_pieces c33d5904af6eb907f c215d7fa1d6fa75f5 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    15 1 (by exact @ca7242307319b204a) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c0089543774bd29b5 : Universal (edge c14ed244f65b151a3) 16 :=
  combine_pieces c14ed244f65b151a3 c79c468a6557d2cd2 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10]).get
    16 1 (by exact @c15c0b74a9f7196a2) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c5582e7b0601ec144 : Universal (edge c071a178febd867e0) 12 :=
  LeafCertificates.relabel c071a178febd867e0 c7823784e1169c963 ([1, 2, 0, 7, 8, 3, 4, 5, 6]).get true (by decide) (by decide) (by exact @c2e2bafb58e7e5a3c) (by decide)

theorem cfa4c193923ccb131 : Universal (edge c8bbcb97ab9fe73c4) 20 :=
  combine_pieces c8bbcb97ab9fe73c4 c6cefcca97abb9c27 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inr 0, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 1 (by exact @c15eb61f0f0db6bb6) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem cffd80ef1d684a78a : Universal (edge c2e18986bb6a172cc) 19 :=
  by_window ([c58abedcf757b131d, c371d17231054d4ca, c844cf13ca342d0fe] : List (Rule (edge c2e18986bb6a172cc))).get 19 8 0 (by decide) (by decide)

def ce4787aac999ae304 : Rule (edge cc9d0cb8a54c65b00) :=
  labelled_rule cc9d0cb8a54c65b00 c4781a4657d72e7b6 c2d6c4da6ac8dcdec ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0]).get
    1 18 (by exact @cd06fbaed28e3fe49) (by exact @c08830770f24c670b) (by decide) (by decide)

def c3aadbbf3649d19b1 : Rule (edge cc9d0cb8a54c65b00) :=
  labelled_rule cc9d0cb8a54c65b00 c506505ea77394bb5 cb17bdafdc81799c7 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ())]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @cb7ecbcef46db8235) (by decide) (by decide)

theorem c9b8a4269e72ceaf0 : Universal (edge ced01f9c9b5c59624) 12 :=
  by_window ([cb2ca2d484975d7b2, c7cb610ecb046e73a, ccc4c78ea3ee2810f] : List (Rule (edge ced01f9c9b5c59624))).get 12 0 6 (by decide) (by decide)

theorem ce4a0b7c4ecf0f755 : Universal (edge c4825fe9cec0b7bd5) 18 :=
  by_window ([c6620957cbaa553bf, cdec298d45c742ae3, ca555dbb14d1ca1c6] : List (Rule (edge c4825fe9cec0b7bd5))).get 18 3 4 (by decide) (by decide)

def cd3256a6b2dd037e1 : Rule (edge c938bd8e8bf9f6715) :=
  labelled_rule c938bd8e8bf9f6715 c333a878e83ea8d96 cae7bc9e2425e91d0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @cb4f73e39095d11ba) (by decide) (by decide)

def cbb5c0c3cb5ddbe90 : Rule (edge caf24061aaf4b631a) :=
  labelled_rule caf24061aaf4b631a cd7b71325263cef68 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    21 0 (by exact @cc99f6c9fbc9dc423) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c10236b1e06670f23 : Universal (edge ced9cd27067ee846a) 20 :=
  by_window ([c7fdd03c560c92be3, c04216bfe32a781b8, cdd467dc23b889e8c] : List (Rule (edge ced9cd27067ee846a))).get 20 3 5 (by decide) (by decide)

def ca3eab1f6ee4f4a12 : Rule (edge caf24061aaf4b631a) :=
  labelled_rule caf24061aaf4b631a c333a878e83ea8d96 c7b69021431a5bb19 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 12), .inr (.inl 13)]).get
    3 24 (by exact @c23283b870e88006f) (by exact @cbf31ac7fb92ae368) (by decide) (by decide)

def c393df8286e0df147 : Rule (edge c4eeacf4c40375f8a) :=
  labelled_rule c4eeacf4c40375f8a c811a1b957db76496 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    17 0 (by exact @c4de88a15cea1b3cf) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7b7948655754d5b4 : Universal (edge c0185da79f2aaf14b) 10 :=
  by_window ([c7bad6b27ccec8f95, cec7659bd2295473d] : List (Rule (edge c0185da79f2aaf14b))).get 10 0 5 (by decide) (by decide)

def c00dd1a1e17cd1ccb : Rule (edge c7d12a2d41ecffa9f) :=
  labelled_rule c7d12a2d41ecffa9f c33d7e994ca1fd3d8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12]).get
    15 0 (by exact @c847ba40d4853f49b) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cca04977c0a300e48 : Rule (edge cd52af4cdd91460e6) :=
  labelled_rule cd52af4cdd91460e6 c8d34914092748df0 c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 4, .inl 5, .inl 6, .inl 7]).get
    8 3 (by exact @c372bb3f2c403cc77) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c145ed83be27a039a : Universal (edge cfb822fd9407456a5) 16 :=
  by_window ([cd1cd0fdaa8ad6d51, c8364b2649efd4c91] : List (Rule (edge cfb822fd9407456a5))).get 16 8 0 (by decide) (by decide)

theorem c005fd050e7aa17af : Universal (edge c607a884cafc2fb48) 18 :=
  ScoreSeed.by_scores ([c69e9001a010cee2a, c87bf92e79626b888, cccbaa2a68941a61f, ccdbdeed1a8f30c52] : List (Rule (edge c607a884cafc2fb48))).get 18 8 9 (by decide) c981f760620d9d5f2

def c53b17c5ef18439b4 : Rule (edge cd2b71e5ea85acf40) :=
  labelled_rule cd2b71e5ea85acf40 c318e866e782d32cc c031fa773b544c249 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 12)]).get
    2 20 (by exact @cdc2b1b079392c4a9) (by exact @c12b43057124f3d96) (by decide) (by decide)

def ccc9f47bf5b5d3b0b : Rule (edge cddfaa4c025573be2) :=
  labelled_rule cddfaa4c025573be2 ca3c8a7caadfa0aaa c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    20 0 (by exact @c6eae869325afc894) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c89a4503add0d8ca7 : Universal (edge cdd343cf35368bb5e) 16 :=
  combine_pieces cdd343cf35368bb5e cbff43dd24e9c24cc c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    16 1 (by exact @c2e1fc59b9cb96711) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c89ed833abafbcb3e : Rule (edge c9600e77c83bb3bb4) :=
  labelled_rule c9600e77c83bb3bb4 ce1fbfb5cd67674ef c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    18 0 (by exact @cbfd90ae40b9fcad1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c9854cdea0c465087 : Rule (edge ce856827bc66cb233) :=
  labelled_rule ce856827bc66cb233 cee72dbe2436093ec c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13]).get
    16 0 (by exact @c5dd663f53f4319b9) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c09de400418dea943 : Universal (edge ce1b93ec524cd37e3) 20 :=
  by_window ([cf2d30719a3694c3e, c8172339278be963d] : List (Rule (edge ce1b93ec524cd37e3))).get 20 10 0 (by decide) (by decide)

theorem ca24a5cd8bcac82c3 : Universal (edge cbfe325657016cc90) 22 :=
  ScoreSeed.by_scores ([c8c0bb28cd3773992, c2b0cb91f0d394677, c7d383a7b315eb8ee, c06797fd783b6c865] : List (Rule (edge cbfe325657016cc90))).get 22 10 11 (by decide) ce761f397d5d91ca6

theorem c8dabe8b4ed8a66c4 : Universal (edge c92c2747f5219a0d8) 18 :=
  combine_pieces c92c2747f5219a0d8 c2d6c4da6ac8dcdec c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    18 1 (by exact @c08830770f24c670b) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem c584279a77e354ab0 : Universal (edge c1f15cf5a04fb562e) 18 :=
  combine_pieces c1f15cf5a04fb562e c2d6c4da6ac8dcdec c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    18 2 (by exact @c08830770f24c670b) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem c84877335322565eb : Universal (edge c3c35d42e409aedaf) 18 :=
  combine_pieces c3c35d42e409aedaf c2d6c4da6ac8dcdec c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    18 3 (by exact @c08830770f24c670b) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c82d95f63ca97f77d : Universal (edge c52099fecb62c3fd8) 18 :=
  combine_pieces c52099fecb62c3fd8 c2d6c4da6ac8dcdec c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    18 4 (by exact @c08830770f24c670b) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c871fa337b176fc0e : Universal (edge ccf38316e03cf78df) 18 :=
  combine_pieces ccf38316e03cf78df c2d6c4da6ac8dcdec c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    18 5 (by exact @c08830770f24c670b) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

def cf9b325c5989174d3 : Rule (edge ce677a5f2b47fd699) :=
  labelled_rule ce677a5f2b47fd699 c4038fb9b25c265fd c2d6c4da6ac8dcdec ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3]).get
    4 18 (by exact @cc08c759421f57f75) (by exact @c08830770f24c670b) (by decide) (by decide)

def ccc1a5c9031ab7446 : Rule (edge c6a19cc5c958ef656) :=
  labelled_rule c6a19cc5c958ef656 c333a878e83ea8d96 c2d6c4da6ac8dcdec ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 18 (by exact @c23283b870e88006f) (by exact @c08830770f24c670b) (by decide) (by decide)

theorem c56e1dbc6bcc42ffb : Universal (edge c35e8e964dd0338b2) 20 :=
  combine_pieces c35e8e964dd0338b2 cb5e1a7131de6701f c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1]).get
    20 2 (by exact @cabf53a0a6b0ecf6d) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

theorem cff668330e6afbe5f : Universal (edge c1460d61fa34c5f79) 20 :=
  combine_pieces c1460d61fa34c5f79 cb5e1a7131de6701f c333a878e83ea8d96 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2]).get
    20 3 (by exact @cabf53a0a6b0ecf6d) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem c2e18df6a4be7639a : Universal (edge c06a9f3165f373500) 20 :=
  combine_pieces c06a9f3165f373500 cb5e1a7131de6701f c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3]).get
    20 4 (by exact @cabf53a0a6b0ecf6d) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c56755319794a5ca3 : Universal (edge cd42fd0b0e1ccd20e) 20 :=
  combine_pieces cd42fd0b0e1ccd20e cb5e1a7131de6701f c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4]).get
    20 5 (by exact @cabf53a0a6b0ecf6d) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c30f8a05872d33ba9 : Universal (edge c383c54d82396f97e) 20 :=
  combine_pieces c383c54d82396f97e cb5e1a7131de6701f c610b7f39ce6e06a1 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]).get
    20 6 (by exact @cabf53a0a6b0ecf6d) (by exact @c3ce7e2d578d5b7e1) (by decide) (by decide)

theorem cb68ad21b9d93056d : Universal (edge c80ac6893fc124f95) 20 :=
  combine_pieces c80ac6893fc124f95 cb5e1a7131de6701f c8fc51f7eb37c7936 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]).get
    20 7 (by exact @cabf53a0a6b0ecf6d) (by exact @c9a42a21c55c730d0) (by decide) (by decide)

theorem cdff3f0aed8129e77 : Universal (edge c927cb0b667b04fdf) 8 :=
  by_window ([c9badb93ec8578a0e, ce6f1bf4f6874ec9c] : List (Rule (edge c927cb0b667b04fdf))).get 8 0 4 (by decide) (by decide)

def c80dac64ad1ac6cca : Rule (edge cae5f687882174e67) :=
  labelled_rule cae5f687882174e67 c23c160a343dda29e c4f8badc6a305dde0 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    5 11 (by exact @c3eac7d81e22cfc6b) (by exact @c1d059fb97f229c07) (by decide) (by decide)

def c46a32393bf130cb6 : Rule (edge ced6eb7352d75cc33) :=
  labelled_rule ced6eb7352d75cc33 c318e866e782d32cc c39afaebc3999e4c2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1]).get
    2 14 (by exact @cdc2b1b079392c4a9) (by exact @cc4087c1397f6af74) (by decide) (by decide)

theorem c3b816155a0ece8c5 : Universal (edge ca72d3b6827406906) 16 :=
  by_window ([c4f02ac652d05ae09, c596150f78604c994] : List (Rule (edge ca72d3b6827406906))).get 16 2 6 (by decide) (by decide)

def c9978adc083e1fb5e : Rule (edge cae5f687882174e67) :=
  labelled_rule cae5f687882174e67 c333a878e83ea8d96 c39afaebc3999e4c2 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 14 (by exact @c23283b870e88006f) (by exact @cc4087c1397f6af74) (by decide) (by decide)

def ce8fbeda74cd0aef1 : Rule (edge c3d6d71c16ffb0ae2) :=
  labelled_rule c3d6d71c16ffb0ae2 c333a878e83ea8d96 c460e0f63b9e6fda4 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c6ffcc013a96b54f5) (by decide) (by decide)

def c1443d3370c66960a : Rule (edge cd750eea381e97f3d) :=
  labelled_rule cd750eea381e97f3d c333a878e83ea8d96 cb5e1a7131de6701f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inr ()), .inl 0, .inl 1, .inl 2]).get
    3 20 (by exact @c23283b870e88006f) (by exact @cabf53a0a6b0ecf6d) (by decide) (by decide)

theorem ce9ea49d95badaed5 : Universal (edge c1728395d5b60798d) 22 :=
  combine_pieces c1728395d5b60798d cae874f234992df7c c7517c4eb6b9365ab ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 10 (by exact @c90be951fb4411891) (by exact @c33502228f278a7e3) (by decide) (by decide)

theorem c7eaa630d16d1ab59 : Universal (edge c57af212c9ad4351f) 15 :=
  combine_pieces c57af212c9ad4351f cc75d4a35d0cdd7f6 c333a878e83ea8d96 ([.inl 0, .inr 0, .inr 1, .inr 2, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8]).get
    15 3 (by exact @c2a80cc858f0d06cc) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem cf9f528e517208996 : Universal (edge c19cd01358dcda60b) 20 :=
  combine_pieces c19cd01358dcda60b cb5e1a7131de6701f c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr 0]).get
    20 1 (by exact @cabf53a0a6b0ecf6d) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

theorem s9pruned (j e : ℕ) (small : 12+j<22) (enough : s9coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c589135ff8ef2b045) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd5116df07d1405f3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c3600e7ac25dda520) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c18c3f6503bb226fc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c4d69a8308d941855) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf6541d7024222bf3 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cfe4da57830b20b58) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4a51f3cc7a729175 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c00a4c86d50826e71) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c884a99ac43df9c33 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c93448a98cd880f05) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8f1fbca319019d84 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c8b06bec9afa95793) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd78bc39e663d2a45 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c4c1446b131cca3c9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c74dd0948570bbbd9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c79a698e728368ad9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5c15c5f368f55f6d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c0a6d2e1646244de4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c58bbadf0c767971b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cf1ded56f17318eca) (by omega)

theorem s9r0t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 0 0) 29 :=
  SingleCatalog.placed _ ccf3d6688d8d1faec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c15d0dfc66db13ddd) (by decide)

theorem s9r1t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 1 0) 31 :=
  SingleCatalog.placed _ ca39bc7584e9e30d7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ca9ce889e5e4ae515) (by decide)

theorem s9r2t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c9ff3e00c59d3442b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cd9d0e4dd4e4c2917) (by decide)

theorem s9r3t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 3 0) 35 :=
  SingleCatalog.placed _ c6c7f733bcac66213 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c8a437328fa5e72bb) (by decide)

theorem s9r4t0 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 4 0) 37 :=
  SingleCatalog.placed _ c59f25d7394fee9d4 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c233060bbee0fb3c2) (by decide)

theorem c08c4d69dd86c3cd1 : Universal (edge c57c489cb79b292f2) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c57c489cb79b292f2))).get ([c6d5afdb11dfd9479, c7b3cffaf52e65d7d] : List (PortOrder.Rule (edge c57c489cb79b292f2))).get 39 19 (by decide) (by decide) (by decide)

theorem c7df811c83217aaab : Universal (edge c63aa66a982e9324e) 18 :=
  combine_pieces c63aa66a982e9324e c45ed36c5632d92ae c5ec801b62eaa2014 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @c19b8117560ea3f80) (by exact @c7d837ab78259280f) (by decide) (by decide)

theorem s9r0t1 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 0 1) 31 :=
  SingleCatalog.placed _ c525d1d461694922b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c5e7e7ee7b4af4374) (by decide)

theorem s9r1t1 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 1 1) 33 :=
  SingleCatalog.placed _ ce3b990b2ac957295 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5f7a683bd8a42eea) (by decide)

theorem s9r2t1 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 2 1) 35 :=
  SingleCatalog.placed _ cf6c7369cfc391561 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cab93a6a27fb1e520) (by decide)

theorem s9r3t1 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 3 1) 37 :=
  SingleCatalog.placed _ c723139187d514644 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c58ef72708a39085c) (by decide)

noncomputable def ce7ce14a2d47f28fa : PortOrder.Rule (edge c2191cce1977f4a66) :=
  PortOrder.labelled c2191cce1977f4a66 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c05bd72c1bf1d04c5 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c05bd72c1bf1d04c5 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c7eca8a73d3276610) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c2191cce1977f4a66.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c05bd72c1bf1d04c5 c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem s9r0t2 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 0 2) 33 :=
  SingleCatalog.placed _ c800929de5591588b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c6402fdef478cfc0e) (by decide)

theorem s9r1t2 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 1 2) 35 :=
  SingleCatalog.placed _ c56ebf14cf02eae5e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @c4ed13c179dba0bd7) (by decide)

theorem s9r2t2 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 2 2) 37 :=
  SingleCatalog.placed _ c8b3d05f9bc04a5ea (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c4e54838dc02eb81d) (by decide)

theorem s9r0t3 : Universal (PendantPivot.Growth (edge ccf3d6688d8d1faec) 10 true 0 3) 35 :=
  SingleCatalog.placed _ c7f526578630fdee9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cd8f00c937814a628) (by decide)

theorem c644d104b88d3d2b3 : Universal (edge c3db4e65cac1a506e) 11 :=
  combine_pieces c3db4e65cac1a506e cb3ec3341bd4e9bcc c333a878e83ea8d96 ([.inl 0, .inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7]).get
    10 3 (by exact @cb80ac28f9a16893f) (by exact @c23283b870e88006f) (by decide) (by decide)

theorem s10pruned (j e : ℕ) (small : 12+j<20) (enough : s10coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cdc72c5d2f5cf6419) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8c8f88694943db2d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce0e556056d975e60) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdd77cdd4abde72c8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb63e71f498ae2c7e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd1d313a9f48c43b9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cdac4e06f286d4624) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccf3d6688d8d1faec (Sum.elim (Option.elim · 2 ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([3, 4, 5]).get) false (by decide) (by decide) (by exact @c15d0dfc66db13ddd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3b24c08fbdf3b9c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c4bff64de919e4409) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3564e8a2ff90d1e2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2b3ccc24c052a696) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7c5cfcdfb444ed7e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c821b96bf1cae703f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c924c6905200f49b6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd46f6c6ee6249b62) (by omega)

theorem s10r0t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 0 0) 29 :=
  SingleCatalog.placed _ c6a2505fd8347b53d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c7ae8d8ef2c375bcd) (by decide)

theorem s10r1t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 1 0) 31 :=
  SingleCatalog.placed _ c74a89c2130a2cebe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ce6782559acfe7ef8) (by decide)

theorem s10r2t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 2 0) 33 :=
  SingleCatalog.placed _ c0533278434fd05f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c832f928b6c1f9ad1) (by decide)

theorem s10r3t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 3 0) 35 :=
  SingleCatalog.placed _ c95fd789c73e6c4f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c8236976064846e0e) (by decide)

theorem s10r4t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 4 0) 37 :=
  SingleCatalog.placed _ ce8f620db5965659d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c208151efb4529636) (by decide)

theorem s10r0t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 0 1) 31 :=
  SingleCatalog.placed _ c0ef42ca3694f29f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd4ed1bcbb8f67290) (by decide)

theorem s10r1t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 1 1) 33 :=
  SingleCatalog.placed _ c6d63455a57197dee (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c826ed7a6ef953559) (by decide)

theorem s10r2t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 2 1) 35 :=
  SingleCatalog.placed _ c7aa7baec3b9ea8af (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c8195fc9a0fed1048) (by decide)

theorem s10r0t2 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 6 true 0 2) 33 :=
  SingleCatalog.placed _ ce3d354c138ba9da7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c46c8df760a141fbe) (by decide)

theorem s11pruned (j e : ℕ) (small : 12+j<20) (enough : s11coreCost j≤e) :
    Universal (PendantPivot.Forward (edge cdc72c5d2f5cf6419) {1} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8c8f88694943db2d (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @ce0e556056d975e60) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cdd77cdd4abde72c8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cb63e71f498ae2c7e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd1d313a9f48c43b9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cdac4e06f286d4624) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ccf3d6688d8d1faec (Sum.elim (Option.elim · 2 ([0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get) ([3, 4, 5]).get) false (by decide) (by decide) (by exact @c15d0dfc66db13ddd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3b24c08fbdf3b9c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c4bff64de919e4409) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3564e8a2ff90d1e2 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c2b3ccc24c052a696) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7c5cfcdfb444ed7e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c821b96bf1cae703f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c924c6905200f49b6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cd46f6c6ee6249b62) (by omega)

theorem s11r0t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 0 0) 29 :=
  SingleCatalog.placed _ c6a2505fd8347b53d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c7ae8d8ef2c375bcd) (by decide)

theorem s11r1t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 1 0) 31 :=
  SingleCatalog.placed _ c74a89c2130a2cebe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @ce6782559acfe7ef8) (by decide)

theorem s11r2t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 2 0) 33 :=
  SingleCatalog.placed _ c0533278434fd05f6 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c832f928b6c1f9ad1) (by decide)

theorem s11r3t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 3 0) 35 :=
  SingleCatalog.placed _ c95fd789c73e6c4f5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c8236976064846e0e) (by decide)

theorem s11r4t0 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 4 0) 37 :=
  SingleCatalog.placed _ ce8f620db5965659d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c208151efb4529636) (by decide)

theorem s11r0t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 0 1) 31 :=
  SingleCatalog.placed _ c0ef42ca3694f29f9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cd4ed1bcbb8f67290) (by decide)

theorem s11r1t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 1 1) 33 :=
  SingleCatalog.placed _ c6d63455a57197dee (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c826ed7a6ef953559) (by decide)

theorem s11r2t1 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 2 1) 35 :=
  SingleCatalog.placed _ c7aa7baec3b9ea8af (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c8195fc9a0fed1048) (by decide)

theorem s11r0t2 : Universal (PendantPivot.Growth (edge c6a2505fd8347b53d) 10 true 0 2) 33 :=
  SingleCatalog.placed _ ce3d354c138ba9da7 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @c46c8df760a141fbe) (by decide)

def cff5aafd4ae909492 : Rule (edge c45e22c9961d0b44b) :=
  labelled_rule c45e22c9961d0b44b c333a878e83ea8d96 cb3ec3341bd4e9bcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7)]).get
    3 10 (by exact @c23283b870e88006f) (by exact @cb80ac28f9a16893f) (by decide) (by decide)

theorem c600425e5d3817195 : Universal (edge cf2ff3bb98f2a991a) 30 :=
  LeafCertificates.relabel cf2ff3bb98f2a991a c6a2505fd8347b53d ([2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 3, 4, 5]).get false (by decide) (by decide) (by exact @c7ae8d8ef2c375bcd) (by decide)

def cc0750c518b83a809 : Rule (edge c6a813629ee11dfd2) :=
  labelled_rule c6a813629ee11dfd2 c4038fb9b25c265fd cb3ec3341bd4e9bcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 10 (by exact @cc08c759421f57f75) (by exact @cb80ac28f9a16893f) (by decide) (by decide)

theorem cca698e51cfa5bdae : Universal (edge cf4d6ea2db44ccdda) 18 :=
  by_window ([c39827c35b8a94757, ca904f6e82c217efe, c2605c7a1820d9829] : List (Rule (edge cf4d6ea2db44ccdda))).get 18 0 9 (by decide) (by decide)

def cc2a054ffe2605b6f : Rule (edge cb98c164bdf59d50c) :=
  labelled_rule cb98c164bdf59d50c c23c160a343dda29e cb3ec3341bd4e9bcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4]).get
    5 10 (by exact @c3eac7d81e22cfc6b) (by exact @cb80ac28f9a16893f) (by decide) (by decide)

theorem ca89de2e119d16f00 : Universal (edge c349405e86a050fcc) 15 :=
  by_window ([c55c1ed3dd5d2c3de, c1008fdc3adebcb2c] : List (Rule (edge c349405e86a050fcc))).get 15 5 0 (by decide) (by decide)

theorem cd96b754aefd5644d : Universal (edge c4d40c0c9e5cebf50) 14 :=
  LeafCertificates.relabel c4d40c0c9e5cebf50 c39afaebc3999e4c2 ([0, 1, 2, 3, 4, 5, 8, 9, 6, 7]).get false (by decide) (by decide) (by exact @cc4087c1397f6af74) (by decide)

def cd0d53791b4f4a5d8 : Rule (edge c2cd775c37af3ca67) :=
  labelled_rule c2cd775c37af3ca67 c318e866e782d32cc c585c15bac3680d99 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inl 0, .inl 1, .inr (.inl 7), .inr (.inl 8)]).get
    2 13 (by exact @cdc2b1b079392c4a9) (by exact @cf754926077ac1ba8) (by decide) (by decide)

def cbcb82209ae1c8545 : Rule (edge c53ceb4532f408bd7) :=
  labelled_rule c53ceb4532f408bd7 c610b7f39ce6e06a1 cb3ec3341bd4e9bcc ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3, .inl 4, .inl 5]).get
    6 10 (by exact @c3ce7e2d578d5b7e1) (by exact @cb80ac28f9a16893f) (by decide) (by decide)

def c751e3be2eee9c075 : Rule (edge c53ceb4532f408bd7) :=
  labelled_rule c53ceb4532f408bd7 c506505ea77394bb5 caa857aac952a0200 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c2a16b0ccd7fd88db) (by decide) (by decide)

def c699f8a373a82103c : Rule (edge c53ceb4532f408bd7) :=
  labelled_rule c53ceb4532f408bd7 c333a878e83ea8d96 c840680501d85e61d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    3 16 (by exact @c23283b870e88006f) (by exact @c1e4dd1594b48093f) (by decide) (by decide)

theorem c19b56654a7d06d2d : Universal (edge cea625ee6940a3e86) 17 :=
  by_window ([c9eddc1e74666972a, ca1e4d107c27774b4] : List (Rule (edge cea625ee6940a3e86))).get 17 6 0 (by decide) (by decide)

def cdc538badae472869 : Rule (edge ce8159cb040556ba7) :=
  labelled_rule ce8159cb040556ba7 c506505ea77394bb5 ca8d86b780cd73e3d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c18f8b3f3e77f1e51) (by decide) (by decide)

def c7988b128724dd881 : Rule (edge c905f27c27605b867) :=
  labelled_rule c905f27c27605b867 c506505ea77394bb5 cab00bb12f0a2f953 ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c0b87fdc4cd6a711a) (by decide) (by decide)

theorem cbbdc9b42e98c653a : Universal (edge c4a06acd45ac1343c) 16 :=
  by_window ([c8b0162f772a8dd80, c2b81eddf53094a50] : List (Rule (edge c4a06acd45ac1343c))).get 16 5 0 (by decide) (by decide)

def c497556dc8bac7b7e : Rule (edge c23007f2e61b168c1) :=
  labelled_rule c23007f2e61b168c1 c506505ea77394bb5 cbcc88beb61de3bf5 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @ce63e3fae3e63af72) (by decide) (by decide)

theorem cf103865c3799e3a9 : Universal (edge c4f7d4704acb9aa40) 24 :=
  combine_pieces c4f7d4704acb9aa40 caf87662ee7cf6ddd cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inr 0, .inr 1, .inl 13, .inl 14]).get
    24 2 (by exact @c14da4faa9d2368d6) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

theorem c73b2e9cab10eac15 : Universal (edge c8c5269fc4b88336b) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8c5269fc4b88336b))).get ([c3d49f0a100fe58b8] : List (PortOrder.Rule (edge c8c5269fc4b88336b))).get 28 14 (by decide) (by decide) (by decide)

theorem c28a4ee6dc3f586db : Universal (edge cd6e9e2628121ea44) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd6e9e2628121ea44))).get ([c688c984540ec3ebe] : List (PortOrder.Rule (edge cd6e9e2628121ea44))).get 30 15 (by decide) (by decide) (by decide)

theorem c444d71b635e8dc50 : Universal (edge c797193b3c0e429ae) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c797193b3c0e429ae))).get ([c196cf15966f7551c] : List (PortOrder.Rule (edge c797193b3c0e429ae))).get 32 16 (by decide) (by decide) (by decide)

theorem ca32ee729591362fa : Universal (edge c0a6df7544a2ba919) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0a6df7544a2ba919))).get ([c8be61bf965158544] : List (PortOrder.Rule (edge c0a6df7544a2ba919))).get 34 17 (by decide) (by decide) (by decide)

theorem c2a75bee6a2802541 : Universal (edge c8583e65daef54aa6) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8583e65daef54aa6))).get ([c60bba0289295eaa0] : List (PortOrder.Rule (edge c8583e65daef54aa6))).get 36 18 (by decide) (by decide) (by decide)

theorem c06cd52dd514d9e3c : Universal (edge cadac98f54b7943b6) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge cadac98f54b7943b6))).get ([c90759bc80ec14626] : List (PortOrder.Rule (edge cadac98f54b7943b6))).get 38 19 (by decide) (by decide) (by decide)

theorem c2ed543f8a3b76e3a : Universal (edge c718630671c5c02c3) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c718630671c5c02c3))).get ([cc06343ca72a22108] : List (PortOrder.Rule (edge c718630671c5c02c3))).get 40 20 (by decide) (by decide) (by decide)

theorem cc8e818a4a492e230 : Universal (edge ca8686ef9dfeb4106) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca8686ef9dfeb4106))).get ([cee7a6843a72cf1dc] : List (PortOrder.Rule (edge ca8686ef9dfeb4106))).get 42 21 (by decide) (by decide) (by decide)

theorem c738520c43f3f870a : Universal (edge c7738d53ab22aa331) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7738d53ab22aa331))).get ([c0021d7c1b4e62491, ce12d0f803c06e060] : List (PortOrder.Rule (edge c7738d53ab22aa331))).get 29 14 (by decide) (by decide) (by decide)

theorem cd128a71b3c46cc70 : Universal (edge cd40e58c98864cb87) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd40e58c98864cb87))).get ([c7e3cf196b4815262, c6c55c5732cb3b5d3] : List (PortOrder.Rule (edge cd40e58c98864cb87))).get 31 15 (by decide) (by decide) (by decide)

theorem cffdadebe5f948e8d : Universal (edge c1a282c2b92837fa7) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1a282c2b92837fa7))).get ([c7593f3fa148db3e4, c79eb8f2b21373506] : List (PortOrder.Rule (edge c1a282c2b92837fa7))).get 33 16 (by decide) (by decide) (by decide)

theorem c87b9216745a3761a : Universal (edge cf78e1bfd80b6b74f) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf78e1bfd80b6b74f))).get ([cdc8f03440a2b61a9, c179134b06d283954] : List (PortOrder.Rule (edge cf78e1bfd80b6b74f))).get 35 17 (by decide) (by decide) (by decide)

theorem cd2a2d56584480973 : Universal (edge c78017daa0b9d4c96) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c78017daa0b9d4c96))).get ([c4139b28f7e06427d, c5cb1a25a6c1cc4c2] : List (PortOrder.Rule (edge c78017daa0b9d4c96))).get 37 18 (by decide) (by decide) (by decide)

theorem c5902afa01104efa8 : Universal (edge c83c8d1e62f3eb7ec) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c83c8d1e62f3eb7ec))).get ([c791d09b046c0d51b, ccd90d50dcfb914ef] : List (PortOrder.Rule (edge c83c8d1e62f3eb7ec))).get 39 19 (by decide) (by decide) (by decide)

theorem c02767639024669eb : Universal (edge c20cbb2dbb86454f0) 18 :=
  combine_pieces c20cbb2dbb86454f0 c45ed36c5632d92ae c5bb7a1ac48fa0d81 ([.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inl 0, .inl 1, .inl 2, .inl 3, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @c19b8117560ea3f80) (by exact @c9b4cb4166ffea7ec) (by decide) (by decide)

theorem cc22976000ae068a4 : Universal (edge cc3ca20434379fa64) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc3ca20434379fa64))).get ([cd1969f7d70e4ad58, ce90b724be1c87f86] : List (PortOrder.Rule (edge cc3ca20434379fa64))).get 31 15 (by decide) (by decide) (by decide)

theorem cbe9341a7cac0f0f8 : Universal (edge c30417d2bc3578ae5) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c30417d2bc3578ae5))).get ([c3aef14ee1661b3e6, cf97a867c705b6922] : List (PortOrder.Rule (edge c30417d2bc3578ae5))).get 33 16 (by decide) (by decide) (by decide)

theorem cc18ec745961c1785 : Universal (edge c3afa68dbc25c128a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3afa68dbc25c128a))).get ([c6b5727aa0fe1e4a3, c216b0604c989ae46] : List (PortOrder.Rule (edge c3afa68dbc25c128a))).get 35 17 (by decide) (by decide) (by decide)

theorem c810e52f3d1669fcf : Universal (edge ca54ce5a1966141bc) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca54ce5a1966141bc))).get ([cf08a9d872ee2ef71, c44ce270e363f28ab] : List (PortOrder.Rule (edge ca54ce5a1966141bc))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def cae9d475c86fc6563 : PortOrder.Rule (edge c9dc831f8650a4003) :=
  PortOrder.labelled c9dc831f8650a4003 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ced58d5cad9915b76 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ced58d5cad9915b76 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c9787fc7b93e6a0b6) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c9dc831f8650a4003.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ced58d5cad9915b76 c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c45807f8a7911f0f3 : Universal (edge cd009f5cd230d9bf1) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd009f5cd230d9bf1))).get ([c4bdcbb3e96c80ee9, c3d83e897fb43ea7e] : List (PortOrder.Rule (edge cd009f5cd230d9bf1))).get 33 16 (by decide) (by decide) (by decide)

theorem c63b64bf2e2f2028e : Universal (edge ceec4223cbbf17487) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ceec4223cbbf17487))).get ([c1a63544cff9fad5f, cea9b5525c63d06bd] : List (PortOrder.Rule (edge ceec4223cbbf17487))).get 35 17 (by decide) (by decide) (by decide)

theorem cf080885e3758cd2e : Universal (edge c77f8d099961a63e4) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c77f8d099961a63e4))).get ([c6f785c69c3f3c85d, cf7a77dbcbf8599a9] : List (PortOrder.Rule (edge c77f8d099961a63e4))).get 37 18 (by decide) (by decide) (by decide)

theorem c7b792d8f04173f37 : Universal (edge c78c42d77b2016d81) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c78c42d77b2016d81))).get ([c86e35d0fbb1aa6e4, c38d3eb2dab1ad254] : List (PortOrder.Rule (edge c78c42d77b2016d81))).get 35 17 (by decide) (by decide) (by decide)

theorem c7a3775300fa9f25a : Universal (edge cadcae52664f8a659) 20 :=
  ScoreSeed.by_scores ([cc8ffc81ea8940efd, c11b1106ce62f8266] : List (Rule (edge cadcae52664f8a659))).get 20 8 10 (by decide) (PortOrder.turn_middle (D:=edge cadcae52664f8a659) (E:=edge c2b85266c4de0420a) (by decide) c8cb4cd31745155f6 (by decide))

theorem c395757dc8c30df48 : Universal (edge c06c78146e8aaafc0) 24 := by
  intro V _ R law room; exact single c0319eabae975715f R law (by change 24≤_; omega)

theorem c797684985f2a256e : Universal (edge c176190d17fc169f3) 26 := by
  intro V _ R law room; exact single c5e8af3d832811ca0 R law (by change 26≤_; omega)

theorem c5e8abc9ca6b73237 : Universal (edge c6cd4bdcdadca715a) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6cd4bdcdadca715a))).get ([cdb0c92cfb6ba82a7] : List (PortOrder.Rule (edge c6cd4bdcdadca715a))).get 28 14 (by decide) (by decide) (by decide)

theorem c21603b8395d42783 : Universal (edge cdf473adef95a5ec6) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdf473adef95a5ec6))).get ([c499948f5fffb20bc] : List (PortOrder.Rule (edge cdf473adef95a5ec6))).get 32 16 (by decide) (by decide) (by decide)

theorem c68d619a824893c63 : Universal (edge caf8f203929faefaf) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge caf8f203929faefaf))).get ([c117fda49e8101ad2] : List (PortOrder.Rule (edge caf8f203929faefaf))).get 34 17 (by decide) (by decide) (by decide)

theorem c871769c0bf253d0a : Universal (edge c440b4ff571c7730c) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c440b4ff571c7730c))).get ([c270e52d9e5424fbf] : List (PortOrder.Rule (edge c440b4ff571c7730c))).get 36 18 (by decide) (by decide) (by decide)

theorem c74785a99f38d2c95 : Universal (edge ccffe139a17f9ece9) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccffe139a17f9ece9))).get ([c2f47e10e88fba3fd] : List (PortOrder.Rule (edge ccffe139a17f9ece9))).get 38 19 (by decide) (by decide) (by decide)

theorem cd0f456845c831fad : Universal (edge c733d430da75a704e) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c733d430da75a704e))).get ([cb1926811e6c94987, c654837266d02a925] : List (PortOrder.Rule (edge c733d430da75a704e))).get 29 14 (by decide) (by decide) (by decide)

theorem c78b9082b4e1a37d4 : Universal (edge cadb00f671d61aa32) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cadb00f671d61aa32))).get ([cc8e1ed8203ba0548, c44f13fbfc521d3d7] : List (PortOrder.Rule (edge cadb00f671d61aa32))).get 31 15 (by decide) (by decide) (by decide)

theorem cc69212ff32762a06 : Universal (edge c0765165e4b16ef1d) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0765165e4b16ef1d))).get ([c96eb61a59f204919, cb6cadd266e73190c] : List (PortOrder.Rule (edge c0765165e4b16ef1d))).get 33 16 (by decide) (by decide) (by decide)

theorem c2b9d7bfd31c7668b : Universal (edge cc9a5027ac077d291) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc9a5027ac077d291))).get ([cd37336c18190dcc3, c43a9353487e6ec54] : List (PortOrder.Rule (edge cc9a5027ac077d291))).get 35 17 (by decide) (by decide) (by decide)

theorem c420ef74ca424c418 : Universal (edge c0f4e73c5ad79ae27) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c0f4e73c5ad79ae27))).get ([c446f6d7a2bb458a7, cf2883204ae3ec7af] : List (PortOrder.Rule (edge c0f4e73c5ad79ae27))).get 37 18 (by decide) (by decide) (by decide)

theorem c33589eee8087ecfb : Universal (edge c39ba9cb734630c30) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c39ba9cb734630c30))).get ([ca8e7b7478b6fe2c2, c74d4614af0c1ea43] : List (PortOrder.Rule (edge c39ba9cb734630c30))).get 31 15 (by decide) (by decide) (by decide)

theorem cf62d0ecaf9e3a526 : Universal (edge c15e951b39d51184b) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c15e951b39d51184b))).get ([c7d2d70e1c35e7db4, c34f1f90540f41439] : List (PortOrder.Rule (edge c15e951b39d51184b))).get 33 16 (by decide) (by decide) (by decide)

theorem cc33905d577839417 : Universal (edge c78bdbf1e81a6e530) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c78bdbf1e81a6e530))).get ([ceb20f595d5b9adee, c07557cde7de554a5] : List (PortOrder.Rule (edge c78bdbf1e81a6e530))).get 35 17 (by decide) (by decide) (by decide)

theorem cc5ffab916566ad06 : Universal (edge c283ca23b3d22ba35) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c283ca23b3d22ba35))).get ([c99f11d312d4d25d0, ce1cc843f5da91c0b] : List (PortOrder.Rule (edge c283ca23b3d22ba35))).get 33 16 (by decide) (by decide) (by decide)

theorem c4d585c9fee6d7e40 : Universal (edge c39d97fca582cb076) 24 := by
  intro V _ R law room; exact single c5ae424596b4b3ffd R law (by change 24≤_; omega)

theorem c05936ed1aed493da : Universal (edge cb37a94d70b64f391) 26 := by
  intro V _ R law room; exact single cf98ec00032e709e8 R law (by change 26≤_; omega)

theorem c7ea31adf6ffd9d24 : Universal (edge c46b9fdc3a5cbebfb) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c46b9fdc3a5cbebfb))).get ([ca313e7e3325e1fd5] : List (PortOrder.Rule (edge c46b9fdc3a5cbebfb))).get 28 14 (by decide) (by decide) (by decide)

theorem c6de7515886614342 : Universal (edge c5bbfc860a9fee6b4) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5bbfc860a9fee6b4))).get ([cc335d8a851d37bc1] : List (PortOrder.Rule (edge c5bbfc860a9fee6b4))).get 30 15 (by decide) (by decide) (by decide)

theorem c71bf222ab0bce9cf : Universal (edge ccaacb2dec8e72cb4) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccaacb2dec8e72cb4))).get ([cdf3c2ff13bf5aaaa] : List (PortOrder.Rule (edge ccaacb2dec8e72cb4))).get 32 16 (by decide) (by decide) (by decide)

theorem cc483d7e1e10f0b91 : Universal (edge c4306416c06b002ee) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4306416c06b002ee))).get ([c41e0aef908db8ad8] : List (PortOrder.Rule (edge c4306416c06b002ee))).get 34 17 (by decide) (by decide) (by decide)

theorem cc67825ae9621f7aa : Universal (edge c68ef455f8b1a34e0) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c68ef455f8b1a34e0))).get ([c00f0b84b71293e15] : List (PortOrder.Rule (edge c68ef455f8b1a34e0))).get 36 18 (by decide) (by decide) (by decide)

theorem c27cc2bb39b9a0d01 : Universal (edge ce41a9d091c38e6d1) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce41a9d091c38e6d1))).get ([cc1b21328e9257b0c] : List (PortOrder.Rule (edge ce41a9d091c38e6d1))).get 38 19 (by decide) (by decide) (by decide)

theorem c1f1ff886c7103d78 : Universal (edge ccd9c7160e087cb55) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge ccd9c7160e087cb55))).get ([c2128cfa2a7f797f8] : List (PortOrder.Rule (edge ccd9c7160e087cb55))).get 40 20 (by decide) (by decide) (by decide)

theorem c883ef466e97c10ed : Universal (edge c895485ff7e1ffaeb) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c895485ff7e1ffaeb))).get ([ccb14f24a8ba2bc57] : List (PortOrder.Rule (edge c895485ff7e1ffaeb))).get 42 21 (by decide) (by decide) (by decide)

theorem c001a644b2a0be6c5 : Universal (edge c32d6cf5ecb249391) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c32d6cf5ecb249391))).get ([cb872747042642ade, cb045d3f94426c356] : List (PortOrder.Rule (edge c32d6cf5ecb249391))).get 29 14 (by decide) (by decide) (by decide)

theorem c98da9b4717e776ef : Universal (edge c41443124a8848f1f) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c41443124a8848f1f))).get ([ccf1d78d4f1047f7b, c9e8adc360a7dfc83] : List (PortOrder.Rule (edge c41443124a8848f1f))).get 31 15 (by decide) (by decide) (by decide)

theorem c34de7a912d3d1f9b : Universal (edge c142faca0aae5e590) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c142faca0aae5e590))).get ([c815cb37553df4f3c, c08611686f175c5ea] : List (PortOrder.Rule (edge c142faca0aae5e590))).get 33 16 (by decide) (by decide) (by decide)

theorem c49488229f4c00024 : Universal (edge ca26321a3df73c16a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca26321a3df73c16a))).get ([c268d0f2f95b15368, ce51c444b1525dfff] : List (PortOrder.Rule (edge ca26321a3df73c16a))).get 35 17 (by decide) (by decide) (by decide)

theorem cf3aeb552ced33037 : Universal (edge c7599cc4ba1065458) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7599cc4ba1065458))).get ([c6c65520776b61884, cafaae0d4ecc224d8] : List (PortOrder.Rule (edge c7599cc4ba1065458))).get 37 18 (by decide) (by decide) (by decide)

theorem cd1017b229e980d1f : Universal (edge c4f42cee5fec65978) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4f42cee5fec65978))).get ([c7cbc9d412b4d2c87, cc27d7d58aafccd35] : List (PortOrder.Rule (edge c4f42cee5fec65978))).get 39 19 (by decide) (by decide) (by decide)

theorem ca4714620f0e503cb : Universal (edge ce1075fb1c680f253) 18 :=
  combine_pieces ce1075fb1c680f253 c45ed36c5632d92ae ce694b353eee15917 ([.inr 0, .inl 0, .inl 1, .inl 2, .inl 3, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9]).get
    18 8 (by exact @c19b8117560ea3f80) (by exact @c95041e7cf40f304b) (by decide) (by decide)

theorem c0839a078c6e3d5b5 : Universal (edge c8173fd9c54e53962) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8173fd9c54e53962))).get ([c27947a3600623b69, ccf2b89f7c2b6c08c] : List (PortOrder.Rule (edge c8173fd9c54e53962))).get 31 15 (by decide) (by decide) (by decide)

theorem cb7e15103ec84ccfd : Universal (edge c8ac280b21b7d5dca) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c8ac280b21b7d5dca))).get ([cb3eb4f1ba21dc96f, c1651c68b05a734cf] : List (PortOrder.Rule (edge c8ac280b21b7d5dca))).get 33 16 (by decide) (by decide) (by decide)

theorem c48c3b741fecaa27f : Universal (edge cb69229bbc3ee94f9) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb69229bbc3ee94f9))).get ([c8cb94914b2ff4133, c3628cfadbccd3683] : List (PortOrder.Rule (edge cb69229bbc3ee94f9))).get 35 17 (by decide) (by decide) (by decide)

theorem c6a032387ea3ccb94 : Universal (edge c424245a2a9daafef) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c424245a2a9daafef))).get ([cac5dd6ba0224c4e3, c7a3b1563946981be] : List (PortOrder.Rule (edge c424245a2a9daafef))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def c78d0c74040145b61 : PortOrder.Rule (edge cd02511b377cfa42c) :=
  PortOrder.labelled cd02511b377cfa42c (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6d657c8a5814c89c c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c6d657c8a5814c89c c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c50fe47f7253681bc) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show cd02511b377cfa42c.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c6d657c8a5814c89c c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c36652c6f8007c9d8 : Universal (edge cc17a3c9e3a692983) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc17a3c9e3a692983))).get ([cc9ccaf676c97b7e1, c88b573c3fcfb088d] : List (PortOrder.Rule (edge cc17a3c9e3a692983))).get 33 16 (by decide) (by decide) (by decide)

theorem c2184241e2556d1a5 : Universal (edge c79752645f0b8ba09) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c79752645f0b8ba09))).get ([c55a31a3f0a9ca96e, c9ff6e435b3251920] : List (PortOrder.Rule (edge c79752645f0b8ba09))).get 35 17 (by decide) (by decide) (by decide)

theorem c7c154fb1ccb4793d : Universal (edge ca0b285e781984d6a) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca0b285e781984d6a))).get ([c30ec504dcf216538, ced710b6d08a7a0c3] : List (PortOrder.Rule (edge ca0b285e781984d6a))).get 37 18 (by decide) (by decide) (by decide)

theorem c914ba1eaea926bc3 : Universal (edge c642de4ea65344696) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c642de4ea65344696))).get ([c82a4b96cdbdc4284, c668890937e52e0af] : List (PortOrder.Rule (edge c642de4ea65344696))).get 35 17 (by decide) (by decide) (by decide)

def cddd138d907ab67ed : Rule (edge c1ee757ea4eb6cbf4) :=
  labelled_rule c1ee757ea4eb6cbf4 c506505ea77394bb5 c90a498eed65ab902 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 13 (by exact @c7227043c9b76d235) (by exact @c439596c2f7b87480) (by decide) (by decide)

theorem c352f59afea87fe11 : Universal (edge cd65a06c0c65bc0dc) 24 := by
  intro V _ R law room; exact single cd7b0a9f22d4277ad R law (by change 24≤_; omega)

theorem c130a96b8f24ed480 : Universal (edge c7ab2c7a34dc16310) 26 := by
  intro V _ R law room; exact single c44b5307369aae5f3 R law (by change 26≤_; omega)

theorem c47692da1ec519ab3 : Universal (edge c6b5f2c0fda9374b4) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6b5f2c0fda9374b4))).get ([ce1ddd27f770555ac] : List (PortOrder.Rule (edge c6b5f2c0fda9374b4))).get 28 14 (by decide) (by decide) (by decide)

theorem cb1a2d4645823267a : Universal (edge c6790d2dae3defd2b) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6790d2dae3defd2b))).get ([c7e1952c8b64376f5] : List (PortOrder.Rule (edge c6790d2dae3defd2b))).get 30 15 (by decide) (by decide) (by decide)

theorem c61831a06e63c6ce8 : Universal (edge c59267eb382d6af66) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c59267eb382d6af66))).get ([cd39d9ef2820ad9cc] : List (PortOrder.Rule (edge c59267eb382d6af66))).get 32 16 (by decide) (by decide) (by decide)

theorem c2d24fd0ccc958e7e : Universal (edge c9ec200029b1ee7f6) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9ec200029b1ee7f6))).get ([c65975db9baccbca7] : List (PortOrder.Rule (edge c9ec200029b1ee7f6))).get 34 17 (by decide) (by decide) (by decide)

theorem ccde26ea724cd43b5 : Universal (edge c75c79adcd764a70f) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c75c79adcd764a70f))).get ([cde603fd048961952] : List (PortOrder.Rule (edge c75c79adcd764a70f))).get 36 18 (by decide) (by decide) (by decide)

theorem cda2e4c03d9447961 : Universal (edge c585cc591a8ddab39) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c585cc591a8ddab39))).get ([ccdb52990dbf36883] : List (PortOrder.Rule (edge c585cc591a8ddab39))).get 38 19 (by decide) (by decide) (by decide)

theorem c3e8528faa0a55761 : Universal (edge c3a9c20a49a3f8785) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3a9c20a49a3f8785))).get ([cad2fb64964e2b01d] : List (PortOrder.Rule (edge c3a9c20a49a3f8785))).get 40 20 (by decide) (by decide) (by decide)

theorem c2ed0c32a9820b3bf : Universal (edge cdded49ff8987272c) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdded49ff8987272c))).get ([c84f4c5085ec6886d, c375015d8b8b3ef09] : List (PortOrder.Rule (edge cdded49ff8987272c))).get 29 14 (by decide) (by decide) (by decide)

theorem cff64eee51da45134 : Universal (edge c3c12307c1818cfa5) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3c12307c1818cfa5))).get ([c6c61e6f50a3c6073, c1c4185e0d5096fd1] : List (PortOrder.Rule (edge c3c12307c1818cfa5))).get 31 15 (by decide) (by decide) (by decide)

theorem c136c84942428090f : Universal (edge ca94ad8ba230aa308) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca94ad8ba230aa308))).get ([cbf7cc2851d783eec, c325ec84a0526aabd] : List (PortOrder.Rule (edge ca94ad8ba230aa308))).get 33 16 (by decide) (by decide) (by decide)

theorem c4b29807ea462f4f6 : Universal (edge c340a592a89e0609c) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c340a592a89e0609c))).get ([ccdb05b0b8b2c4314, c82c1759fe86fd900] : List (PortOrder.Rule (edge c340a592a89e0609c))).get 35 17 (by decide) (by decide) (by decide)

theorem c9b0e2aebefb8105b : Universal (edge cce0837e41c27f046) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cce0837e41c27f046))).get ([c390b36ab2e2fdf33, c5b9903434c3738b3] : List (PortOrder.Rule (edge cce0837e41c27f046))).get 37 18 (by decide) (by decide) (by decide)

theorem cb7689232cce2c585 : Universal (edge c5cba3cfdd4f02e8e) 39 :=
  PortOrder.by_crossing ([] : List (Rule (edge c5cba3cfdd4f02e8e))).get ([c3424f7a892ea3735, cd29ec2f6065df4d8] : List (PortOrder.Rule (edge c5cba3cfdd4f02e8e))).get 39 19 (by decide) (by decide) (by decide)

theorem c44b5b52892504535 : Universal (edge ce3b8f07820a204ba) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce3b8f07820a204ba))).get ([cd7358d6a9ffa39e5, cac9dd061511aa7cf] : List (PortOrder.Rule (edge ce3b8f07820a204ba))).get 31 15 (by decide) (by decide) (by decide)

theorem c80cf232c7651f5aa : Universal (edge ca5df482a6ebb1474) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca5df482a6ebb1474))).get ([c3beede57e4309f99, c4f4b7e3a639ec736] : List (PortOrder.Rule (edge ca5df482a6ebb1474))).get 33 16 (by decide) (by decide) (by decide)

theorem c952c0afb5a997a91 : Universal (edge cebb7c82718b04afa) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cebb7c82718b04afa))).get ([c292bf59708b2c3d9, c3390c80730545acb] : List (PortOrder.Rule (edge cebb7c82718b04afa))).get 35 17 (by decide) (by decide) (by decide)

theorem cc6e3868c34cf240a : Universal (edge ce045631c4abebce6) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce045631c4abebce6))).get ([cb9c759c128ed9b0b, c2017f2860d7a3390] : List (PortOrder.Rule (edge ce045631c4abebce6))).get 37 18 (by decide) (by decide) (by decide)

theorem ce7ba4753c6d158ab : Universal (edge c2231c2118939a7f1) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2231c2118939a7f1))).get ([c4a46993aadd56b97, cbf4289816161f242] : List (PortOrder.Rule (edge c2231c2118939a7f1))).get 33 16 (by decide) (by decide) (by decide)

theorem cbbc0315f3868b5d3 : Universal (edge c618793e9c21acc54) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c618793e9c21acc54))).get ([c6dfd1faab0f96cf9, c516ea883e8a6f8ea] : List (PortOrder.Rule (edge c618793e9c21acc54))).get 35 17 (by decide) (by decide) (by decide)

def c708a8fb8e2c521e0 : Rule (edge c711bdb2353d34815) :=
  labelled_rule c711bdb2353d34815 c506505ea77394bb5 c95dec85cceca65fd ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 12 (by exact @c7227043c9b76d235) (by exact @c870e57bec78b4ed7) (by decide) (by decide)

theorem c914b1396d0a61cf1 : Universal (edge c7b18f609782454d0) 24 := by
  intro V _ R law room; exact single c1c62bde8ac45139b R law (by change 24≤_; omega)

theorem cb348c2a473a8d5f8 : Universal (edge cd785e7a6c7fd4ab7) 26 := by
  intro V _ R law room; exact single c6bf2f9561ecc8a04 R law (by change 26≤_; omega)

theorem cbacf5c3fe662445f : Universal (edge ce1073fb52ab942e4) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce1073fb52ab942e4))).get ([cba854332bca491fd] : List (PortOrder.Rule (edge ce1073fb52ab942e4))).get 28 14 (by decide) (by decide) (by decide)

theorem ca455b05ad573062e : Universal (edge c1faf1c2c1fcc0db7) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c1faf1c2c1fcc0db7))).get ([c3e9728a739b0f6d1] : List (PortOrder.Rule (edge c1faf1c2c1fcc0db7))).get 32 16 (by decide) (by decide) (by decide)

theorem c52062d63582ad32d : Universal (edge cd23553e14ae672cb) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd23553e14ae672cb))).get ([c4acdb76670dd3f81] : List (PortOrder.Rule (edge cd23553e14ae672cb))).get 34 17 (by decide) (by decide) (by decide)

theorem c997b590b6ec89a46 : Universal (edge cd1bba3ad515204f7) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd1bba3ad515204f7))).get ([cea6faf6d9e3fd06b] : List (PortOrder.Rule (edge cd1bba3ad515204f7))).get 36 18 (by decide) (by decide) (by decide)

theorem cb32ce7a7d2c016d1 : Universal (edge c6d1d6cdf6675a6c8) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6d1d6cdf6675a6c8))).get ([cbd0a25858d2743a8] : List (PortOrder.Rule (edge c6d1d6cdf6675a6c8))).get 38 19 (by decide) (by decide) (by decide)

def ccaadeeaf17367918 : Rule (edge c1bffbaa4fe1b7989) :=
  labelled_rule c1bffbaa4fe1b7989 cd9a2523627eabad8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cee007342637b11bc) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c278a59912e614b08 : Universal (edge c6ae7a28c4eb8f36d) 20 :=
  ScoreSeed.by_scores ([c019c763b93e48a36, c09e3846f301b53f1, ccd7823d2cd585b5b] : List (Rule (edge c6ae7a28c4eb8f36d))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge c6ae7a28c4eb8f36d) (E:=edge c710ca4a0c79c21de) (by decide) c7f1e7c13bdcf4b9b (by decide))

def c5e6a3781b0f5eae8 : Rule (edge c921f3a1d866042af) :=
  labelled_rule c921f3a1d866042af c4b264a56d3c92b90 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @cf3249927a34b4fac) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c6823c542372c23b6 : Universal (edge ca22c1777c45fd563) 22 :=
  ScoreSeed.by_scores ([ca3239d2cbe4492bc, cbcd2c5dcdd3b015e, c948f7dce944db172] : List (Rule (edge ca22c1777c45fd563))).get 22 9 11 (by decide) (PortOrder.turn_middle (D:=edge ca22c1777c45fd563) (E:=edge c354b4c3cbec33153) (by decide) c63af344e658710fa (by decide))

def c302068b8ede6e9ea : Rule (edge ce775d34d86a7d4e6) :=
  labelled_rule ce775d34d86a7d4e6 c614f91938b18e7b8 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c6eb8fc974df0da7c) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cf9fb3a3f911187ce : Rule (edge cbf91adc4e0044406) :=
  labelled_rule cbf91adc4e0044406 cb46239f4b72304b2 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c8ae5dc1164a43b04) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c1fe51fabaf471f40 : Rule (edge c6accc095fa8c4730) :=
  labelled_rule c6accc095fa8c4730 c506505ea77394bb5 c0e0fc3d3b7d15973 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inr ()), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c2e10b50c323b0a25) (by decide) (by decide)

def c6661322e0f4c9cee : Rule (edge cfd639a2d022786ed) :=
  labelled_rule cfd639a2d022786ed ce4065bc6f629fa01 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cea97f5a39edba53c) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c1b525813bab987d6 : Universal (edge cc3ecbd0ffdac8c2f) 21 :=
  combine_pieces cc3ecbd0ffdac8c2f c12bc9d2d51907628 c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10, .inl 11, .inl 12]).get
    21 2 (by exact @c1b896601ace80f67) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cd218d4981226a698 : Rule (edge cbafae4f2c228a9ec) :=
  labelled_rule cbafae4f2c228a9ec c333a878e83ea8d96 cbd17f4744f72641a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 20 (by exact @c23283b870e88006f) (by exact @c657405c605488888) (by decide) (by decide)

theorem c439e781ffe42457e : Universal (edge c82f1ca41eb263cd6) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c82f1ca41eb263cd6))).get ([c864b2108ce28abbf, c6174ceb455b19291, ccd7fdd4ea10d3605] : List (PortOrder.Rule (edge c82f1ca41eb263cd6))).get 31 15 (by decide) (by decide) (by decide)

theorem ca5ee0ae974d52bcf : Universal (edge c2e0c0cad2f53fac1) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c2e0c0cad2f53fac1))).get ([c6cca3a86380b1188, c0326f2bb5f7a005d, ca26d8f5bbe3af345] : List (PortOrder.Rule (edge c2e0c0cad2f53fac1))).get 33 16 (by decide) (by decide) (by decide)

theorem c692df5e54010f48f : Universal (edge c93cb29503d04687c) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c93cb29503d04687c))).get ([cbcde8d620639eec6, c4a67f25e7b64ed88, c5fd612083296f5f4] : List (PortOrder.Rule (edge c93cb29503d04687c))).get 35 17 (by decide) (by decide) (by decide)

theorem cedde064b59c6b3b8 : Universal (edge cef9d956adfcba375) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cef9d956adfcba375))).get ([c859614f669595557, c3c4b73394cad18e5, c2cb304675be62cd9] : List (PortOrder.Rule (edge cef9d956adfcba375))).get 33 16 (by decide) (by decide) (by decide)

theorem cc9f06b14ae278a85 : Universal (edge cdd996fb7208bfbb2) 20 :=
  ScoreSeed.by_scores ([cf7a6e1907a5455bb, c354240cdb9b3ef41] : List (Rule (edge cdd996fb7208bfbb2))).get 20 8 11 (by decide) (PortOrder.turn_middle (D:=edge cdd996fb7208bfbb2) (E:=edge c1303f23a0f5400ac) (by decide) c6a8ecd64ce65a21b (by decide))

theorem c09c18c22bff63020 : Universal (edge caac52de2b3476866) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge caac52de2b3476866))).get ([cb2497e48ba21490b] : List (PortOrder.Rule (edge caac52de2b3476866))).get 28 14 (by decide) (by decide) (by decide)

theorem c0ecfe42782329df7 : Universal (edge c49b0d42486fd1e32) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c49b0d42486fd1e32))).get ([c6b4d03746381ca0f] : List (PortOrder.Rule (edge c49b0d42486fd1e32))).get 32 16 (by decide) (by decide) (by decide)

theorem cdbcb0c917eb65351 : Universal (edge c23e0c8220ce11a15) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c23e0c8220ce11a15))).get ([cd06f209c38523dd1] : List (PortOrder.Rule (edge c23e0c8220ce11a15))).get 34 17 (by decide) (by decide) (by decide)

theorem c0f02f119784260b3 : Universal (edge ce17169b613f555c9) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce17169b613f555c9))).get ([ceba7149fd3122536] : List (PortOrder.Rule (edge ce17169b613f555c9))).get 36 18 (by decide) (by decide) (by decide)

theorem c9def67e553e6afdf : Universal (edge c9c3579d2d0ec6534) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9c3579d2d0ec6534))).get ([c8762debc0ebc85b9] : List (PortOrder.Rule (edge c9c3579d2d0ec6534))).get 38 19 (by decide) (by decide) (by decide)

def ccc46edd66fb334e3 : Rule (edge ca40c8897f75ff71b) :=
  labelled_rule ca40c8897f75ff71b cbf5be2c467c3d7c9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c1f38e89985cefac4) (by exact @c7227043c9b76d235) (by decide) (by decide)

def ca2b2c2626f206576 : Rule (edge c977bab12b29fff7c) :=
  labelled_rule c977bab12b29fff7c c82b7d832aea1906f c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @c91b3d3b0014c55a1) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c693f41d5ca66fe71 : Rule (edge c81b63ff804dc8837) :=
  labelled_rule c81b63ff804dc8837 c739f0f16c750e604 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c3fcaec0eb4bc9c46) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cba3cba57db294df9 : Rule (edge c1094746c0b0361ed) :=
  labelled_rule c1094746c0b0361ed c981b26b197caf4e9 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18]).get
    20 0 (by exact @cd68caf805ac964d0) (by exact @c7227043c9b76d235) (by decide) (by decide)

def cff64ead4d2c1dd09 : Rule (edge cb360f84607801e9a) :=
  labelled_rule cb360f84607801e9a c333a878e83ea8d96 c7f00e845b8c86435 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    3 19 (by exact @c23283b870e88006f) (by exact @ccd1fc0ed649c820d) (by decide) (by decide)

def c80a8c367a4ed67e6 : Rule (edge cb360f84607801e9a) :=
  labelled_rule cb360f84607801e9a c506505ea77394bb5 cf2b1a7609b0f7e08 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inr ()), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c5a9be8fdd2674771) (by decide) (by decide)

theorem c24a2b97e95221fbd : Universal (edge cea2b02eef00d9f44) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cea2b02eef00d9f44))).get ([c53096703eeec51b3, cbb1ce2fa0c3fa3c0, c6321d4c383fabdf0] : List (PortOrder.Rule (edge cea2b02eef00d9f44))).get 31 15 (by decide) (by decide) (by decide)

theorem cddea8f3421428e22 : Universal (edge cad17512ba6b41278) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cad17512ba6b41278))).get ([c66013ab68d438a20, c9a22b3ead4c59e95, c1c70a4c7cd339410] : List (PortOrder.Rule (edge cad17512ba6b41278))).get 33 16 (by decide) (by decide) (by decide)

theorem cd1e4a469b07fdca8 : Universal (edge cf162d708f64f1f68) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf162d708f64f1f68))).get ([c1aa759e811737d7c, c4b639236b0a3c285, c23770f0fb6133407] : List (PortOrder.Rule (edge cf162d708f64f1f68))).get 35 17 (by decide) (by decide) (by decide)

theorem c0909ae5df554c339 : Universal (edge c4af74ea12235dcb3) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4af74ea12235dcb3))).get ([cd313f46183de35c6, c3440de42d0dd04a1, c27dfeee42ea5b0e8] : List (PortOrder.Rule (edge c4af74ea12235dcb3))).get 33 16 (by decide) (by decide) (by decide)

theorem cd5b861145632b37e : Universal (edge c441eaad3585d70d8) 24 := by
  intro V _ R law room; exact single cc9e6ffb6557bf0db R law (by change 24≤_; omega)

theorem c3d61fb190830432b : Universal (edge c6b8782e37076f63b) 26 := by
  intro V _ R law room; exact single c065190690441fdf4 R law (by change 26≤_; omega)

theorem cee48d8d98cc636d7 : Universal (edge cb7993632ca8440e0) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb7993632ca8440e0))).get ([c7e2f41f3857f957c] : List (PortOrder.Rule (edge cb7993632ca8440e0))).get 28 14 (by decide) (by decide) (by decide)

theorem c360ff1ae0804c0db : Universal (edge cc902be42e07fdc9b) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc902be42e07fdc9b))).get ([c707d7caa05c73b6d] : List (PortOrder.Rule (edge cc902be42e07fdc9b))).get 30 15 (by decide) (by decide) (by decide)

theorem cc9e8e348d6564e58 : Universal (edge ce788419efb47da18) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge ce788419efb47da18))).get ([ce31c832663e6776f] : List (PortOrder.Rule (edge ce788419efb47da18))).get 32 16 (by decide) (by decide) (by decide)

theorem c30e1d6fc24685bb6 : Universal (edge cff21ea2ba614f854) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge cff21ea2ba614f854))).get ([cb08bb593b2835f86] : List (PortOrder.Rule (edge cff21ea2ba614f854))).get 34 17 (by decide) (by decide) (by decide)

theorem c225e9021474c01f6 : Universal (edge c386326124c7ed127) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c386326124c7ed127))).get ([c42ed33b78918a1fe] : List (PortOrder.Rule (edge c386326124c7ed127))).get 36 18 (by decide) (by decide) (by decide)

theorem ccdcf4bc9d319110d : Universal (edge c3ee7797782dc5401) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3ee7797782dc5401))).get ([c5637752e1f871bef] : List (PortOrder.Rule (edge c3ee7797782dc5401))).get 38 19 (by decide) (by decide) (by decide)

theorem cb93b3771fb592791 : Universal (edge c420fe49d5aea08e7) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c420fe49d5aea08e7))).get ([c6b943d5700407b0e] : List (PortOrder.Rule (edge c420fe49d5aea08e7))).get 40 20 (by decide) (by decide) (by decide)

theorem c1c6ef2847e3e3726 : Universal (edge c15dfa9667d437e16) 42 :=
  PortOrder.by_crossing ([] : List (Rule (edge c15dfa9667d437e16))).get ([c67981846e24a5946] : List (PortOrder.Rule (edge c15dfa9667d437e16))).get 42 21 (by decide) (by decide) (by decide)

theorem c6923288140eb92d6 : Universal (edge c7dc30c9306f098aa) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7dc30c9306f098aa))).get ([c572317eb80daf05c, cafffb8bd7ae9e490] : List (PortOrder.Rule (edge c7dc30c9306f098aa))).get 29 14 (by decide) (by decide) (by decide)

theorem c27ffe561bb8f876b : Universal (edge c42403cbbdb66b040) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c42403cbbdb66b040))).get ([cb4626ac5c602aec5, c646bd8d2de7fb0d8] : List (PortOrder.Rule (edge c42403cbbdb66b040))).get 31 15 (by decide) (by decide) (by decide)

theorem ca1957cb97ebe4c14 : Universal (edge c9dc690e6dcec60b9) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c9dc690e6dcec60b9))).get ([ca4d5b66494d928ab, c61ac5fabb216499a] : List (PortOrder.Rule (edge c9dc690e6dcec60b9))).get 33 16 (by decide) (by decide) (by decide)

theorem cd4fbb2c55253dc2d : Universal (edge c706cc5bafb1a3360) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c706cc5bafb1a3360))).get ([c341e0f0f8a630a95, c1990cb97c2b0379b] : List (PortOrder.Rule (edge c706cc5bafb1a3360))).get 35 17 (by decide) (by decide) (by decide)

theorem c5395211007ab3da1 : Universal (edge c4b2a4501590d7ce6) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4b2a4501590d7ce6))).get ([c7787102187390c78, c23ef5839bbc39535] : List (PortOrder.Rule (edge c4b2a4501590d7ce6))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def cef7d267e5081e0b8 : PortOrder.Rule (edge c79a9fe3fe2e07844) :=
  PortOrder.labelled c79a9fe3fe2e07844 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c787268cb4bae273b c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 c787268cb4bae273b c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @cb16b31df9ea07e0c) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c79a9fe3fe2e07844.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 c787268cb4bae273b c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem cbcd0698c09c9d008 : Universal (edge c815b7f403bef8842) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge c815b7f403bef8842))).get ([c1f3bf1b047fa464b, cbc3a1dc20db39d4f] : List (PortOrder.Rule (edge c815b7f403bef8842))).get 31 15 (by decide) (by decide) (by decide)

theorem ceb0d74db3c98127c : Universal (edge c51d051933ff13d54) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c51d051933ff13d54))).get ([c17270776369baccf, cf08e9e96668b8a5a] : List (PortOrder.Rule (edge c51d051933ff13d54))).get 33 16 (by decide) (by decide) (by decide)

theorem c99bd3e71c0a9528e : Universal (edge cfc0f4588d00df420) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cfc0f4588d00df420))).get ([c0400e1ae8f61727f, c554f5ec3a50770ed] : List (PortOrder.Rule (edge cfc0f4588d00df420))).get 35 17 (by decide) (by decide) (by decide)

theorem c7a4bd3a900d82d6b : Universal (edge c483cd921821273f5) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c483cd921821273f5))).get ([c060b1ad7ef9f9046, cedeffa9f2754cca7] : List (PortOrder.Rule (edge c483cd921821273f5))).get 37 18 (by decide) (by decide) (by decide)

theorem c516c53b4f1b29dcc : Universal (edge cce91237435d3f560) 17 :=
  LeafCertificates.relabel cce91237435d3f560 ced58d5cad9915b76 ([2, 5, 6, 7, 8, 9, 0, 10, 1, 3, 4, 11, 12, 13, 14, 15]).get false (by decide) (by decide) (by exact @c9787fc7b93e6a0b6) (by decide)

theorem c9e75fa15d1bfe363 : Universal (edge c558f41897f3ddf18) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c558f41897f3ddf18))).get ([c47be8d274c6eb145, cec18ba77a1cd2bac] : List (PortOrder.Rule (edge c558f41897f3ddf18))).get 33 16 (by decide) (by decide) (by decide)

theorem cfc2bb154d611b69c : Universal (edge cede3711c06357c31) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cede3711c06357c31))).get ([cdac1425686052ab9, c5325bf21b495efd9] : List (PortOrder.Rule (edge cede3711c06357c31))).get 35 17 (by decide) (by decide) (by decide)

theorem c0899ef85d6a2e305 : Universal (edge ca82829115df94c6e) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca82829115df94c6e))).get ([c5f1ac4fd2ea4e708, c3b3c06706a39d6bc] : List (PortOrder.Rule (edge ca82829115df94c6e))).get 37 18 (by decide) (by decide) (by decide)

theorem c068514045a69314f : Universal (edge cd3c14abfbcee35b0) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cd3c14abfbcee35b0))).get ([c45655383c3f2f4b5, c8aaa1adef32ad797] : List (PortOrder.Rule (edge cd3c14abfbcee35b0))).get 35 17 (by decide) (by decide) (by decide)

def c0825c6b5ca73ede8 : Rule (edge c4338381d8aff4486) :=
  labelled_rule c4338381d8aff4486 c506505ea77394bb5 c7d028cb0c3a241ac ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 11 (by exact @c7227043c9b76d235) (by exact @cf09757e398bd842e) (by decide) (by decide)

theorem cb1082fab25298771 : Universal (edge c38c43c5f2de18033) 24 := by
  intro V _ R law room; exact single c58e68a9df063009f R law (by change 24≤_; omega)

theorem cc768499b480a2763 : Universal (edge c7af632f1f44daa90) 26 := by
  intro V _ R law room; exact single c53611a07b03b87d4 R law (by change 26≤_; omega)

theorem c21d8b03a1d98e07a : Universal (edge cb26de1c602c6f006) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge cb26de1c602c6f006))).get ([cfb9ff7c67e0e1114] : List (PortOrder.Rule (edge cb26de1c602c6f006))).get 28 14 (by decide) (by decide) (by decide)

theorem c2531a25444f6bd6a : Universal (edge c6e9279ea05d0a381) 30 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6e9279ea05d0a381))).get ([c5e60bb5ea645ea1a] : List (PortOrder.Rule (edge c6e9279ea05d0a381))).get 30 15 (by decide) (by decide) (by decide)

theorem cbcbcfd02deb14125 : Universal (edge c08216445827e8fb2) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c08216445827e8fb2))).get ([c5dbe3667ecaa424b] : List (PortOrder.Rule (edge c08216445827e8fb2))).get 32 16 (by decide) (by decide) (by decide)

theorem c66bbcea5cf401625 : Universal (edge c4bec77dced841fa5) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c4bec77dced841fa5))).get ([c5c8826fb5a733efd] : List (PortOrder.Rule (edge c4bec77dced841fa5))).get 34 17 (by decide) (by decide) (by decide)

theorem c375cd74df10df5f9 : Universal (edge c22933bd29e62d187) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c22933bd29e62d187))).get ([ca66b732ccdd48282] : List (PortOrder.Rule (edge c22933bd29e62d187))).get 36 18 (by decide) (by decide) (by decide)

theorem c7e84366c84179981 : Universal (edge c015c6155749b883c) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c015c6155749b883c))).get ([c562b406fee3e43ad] : List (PortOrder.Rule (edge c015c6155749b883c))).get 38 19 (by decide) (by decide) (by decide)

theorem ccf4a41b83740f263 : Universal (edge c30ca1789e424bd57) 40 :=
  PortOrder.by_crossing ([] : List (Rule (edge c30ca1789e424bd57))).get ([c921fc4ee982012bf] : List (PortOrder.Rule (edge c30ca1789e424bd57))).get 40 20 (by decide) (by decide) (by decide)

theorem c313e385a6dbee31f : Universal (edge ca925825b7c928a1f) 29 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca925825b7c928a1f))).get ([c335a04a5bbc0ba16, c871353f1c072a88a] : List (PortOrder.Rule (edge ca925825b7c928a1f))).get 29 14 (by decide) (by decide) (by decide)

theorem c09e1ae9583b1ead1 : Universal (edge cf55534ce1c70eaf4) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cf55534ce1c70eaf4))).get ([c13726a9c4a089884, cfd8273c9fd62b750] : List (PortOrder.Rule (edge cf55534ce1c70eaf4))).get 31 15 (by decide) (by decide) (by decide)

theorem c9e49a3b32838bf87 : Universal (edge caafe8cb91029b9fc) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge caafe8cb91029b9fc))).get ([ccf206536f18ab4ea, c44f4fa4a7399005e] : List (PortOrder.Rule (edge caafe8cb91029b9fc))).get 33 16 (by decide) (by decide) (by decide)

theorem c8f9310ad0ee6540f : Universal (edge ca4b8152b5d3bc0e3) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge ca4b8152b5d3bc0e3))).get ([cd4f13ed27f03b3a1, ca6aea33abdce0d1c] : List (PortOrder.Rule (edge ca4b8152b5d3bc0e3))).get 35 17 (by decide) (by decide) (by decide)

theorem c3de67a4935bc4465 : Universal (edge cab4d200a524041d3) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge cab4d200a524041d3))).get ([c76357287a590e8af, c2cd36bc429d64dbf] : List (PortOrder.Rule (edge cab4d200a524041d3))).get 37 18 (by decide) (by decide) (by decide)

noncomputable def ca8622f1147e2d6d5 : PortOrder.Rule (edge c001cd02ceb9cba96) :=
  PortOrder.labelled c001cd02ceb9cba96 (PortOrder.four 0 3 16 0) (PortOrder.four 0 3 17 0) (PortOrder.four 0 19 17 0)
    (PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca36baa4685a8fd63 c506505ea77394bb5) (PortOrder.four_bounds c506505ea77394bb5 c333a878e83ea8d96 ca36baa4685a8fd63 c506505ea77394bb5 (by exact @c7227043c9b76d235) (by exact @c23283b870e88006f) (by exact @c041bc0c3d2bf4c33) (by exact @c7227043c9b76d235))
    c65fd8eb8f2da6b68 (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show c001cd02ceb9cba96.all (fun e =>
      decide (AdaptiveReserve.Arc id (fun p => edge ((PortOrder.forests c506505ea77394bb5 c333a878e83ea8d96 ca36baa4685a8fd63 c506505ea77394bb5) p)) (c65fd8eb8f2da6b68 e.1) (c65fd8eb8f2da6b68 e.2)))=true by decide) e he))
    [(false,false), (true,false), (false,true), (true,true)] (by decide) (by decide) (by decide) (by decide)

theorem c28abcb536ee41808 : Universal (edge cc148e2912db7c1c2) 31 :=
  PortOrder.by_crossing ([] : List (Rule (edge cc148e2912db7c1c2))).get ([c8c6d7a7e6c0435e0, c148468bb0b261dff] : List (PortOrder.Rule (edge cc148e2912db7c1c2))).get 31 15 (by decide) (by decide) (by decide)

theorem cc30418cbc25c3b82 : Universal (edge cbb11a530cbbbbd77) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge cbb11a530cbbbbd77))).get ([c4bbf95d4c4772114, cf453fc9ed886380b] : List (PortOrder.Rule (edge cbb11a530cbbbbd77))).get 33 16 (by decide) (by decide) (by decide)

theorem cbe081109c3f2115f : Universal (edge c6a8303f0916577a7) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge c6a8303f0916577a7))).get ([c4928eb73d62c1c9c, c9c652b5b803659a1] : List (PortOrder.Rule (edge c6a8303f0916577a7))).get 35 17 (by decide) (by decide) (by decide)

theorem cb0cb86922c83604f : Universal (edge c66d88a30cd8a09e4) 37 :=
  PortOrder.by_crossing ([] : List (Rule (edge c66d88a30cd8a09e4))).get ([c312e1d7ef65d44dc, c1f5212e3d67d6145] : List (PortOrder.Rule (edge c66d88a30cd8a09e4))).get 37 18 (by decide) (by decide) (by decide)

theorem c0e0c29ab5f2abfd1 : Universal (edge c545eacfbc26d9db8) 33 :=
  PortOrder.by_crossing ([] : List (Rule (edge c545eacfbc26d9db8))).get ([ce984ed86418168b3, c310400f73f88cc45] : List (PortOrder.Rule (edge c545eacfbc26d9db8))).get 33 16 (by decide) (by decide) (by decide)

theorem c4ac1bad1524832f4 : Universal (edge cdcd4a2fbe790978a) 35 :=
  PortOrder.by_crossing ([] : List (Rule (edge cdcd4a2fbe790978a))).get ([cb18d014c519c5a83, c11d02cebd99d5d42] : List (PortOrder.Rule (edge cdcd4a2fbe790978a))).get 35 17 (by decide) (by decide) (by decide)

theorem c68135df548ab6eb0 : Universal (edge c9f92b8c721cb06d1) 14 :=
  by_window ([c44158d35525d1eca, c2bbbbed5ce70aeea] : List (Rule (edge c9f92b8c721cb06d1))).get 14 0 7 (by decide) (by decide)

theorem c75a1fac2b77a279c : Universal (edge c5c3635450d88ff3c) 24 := by
  intro V _ R law room; exact single cc79dc51f5d12e556 R law (by change 24≤_; omega)

theorem ccdc9e6cc2abc6dec : Universal (edge c095aba18f9e291d5) 26 := by
  intro V _ R law room; exact single cb9341c05de348152 R law (by change 26≤_; omega)

theorem c3eb9541d3ea9077a : Universal (edge c242f6e52feaa4bca) 28 :=
  PortOrder.by_crossing ([] : List (Rule (edge c242f6e52feaa4bca))).get ([c6394192952829695] : List (PortOrder.Rule (edge c242f6e52feaa4bca))).get 28 14 (by decide) (by decide) (by decide)

theorem cd4ec3f45a4b20f97 : Universal (edge c7794c8ae595f9b28) 32 :=
  PortOrder.by_crossing ([] : List (Rule (edge c7794c8ae595f9b28))).get ([ccffdff6a98fd6ebd] : List (PortOrder.Rule (edge c7794c8ae595f9b28))).get 32 16 (by decide) (by decide) (by decide)

theorem cbb54f0138dd3f4eb : Universal (edge c98ded2348eb81883) 34 :=
  PortOrder.by_crossing ([] : List (Rule (edge c98ded2348eb81883))).get ([c77109dcc0405a174] : List (PortOrder.Rule (edge c98ded2348eb81883))).get 34 17 (by decide) (by decide) (by decide)

theorem cfdaaea07c17c2f0c : Universal (edge c3ef39829798ba0f5) 36 :=
  PortOrder.by_crossing ([] : List (Rule (edge c3ef39829798ba0f5))).get ([c20166a22f73cd1a2] : List (PortOrder.Rule (edge c3ef39829798ba0f5))).get 36 18 (by decide) (by decide) (by decide)

theorem c2fd2323c2be7d045 : Universal (edge c64f07dac15a4611c) 38 :=
  PortOrder.by_crossing ([] : List (Rule (edge c64f07dac15a4611c))).get ([cf11dcd4fdb545400] : List (PortOrder.Rule (edge c64f07dac15a4611c))).get 38 19 (by decide) (by decide) (by decide)

def cfdd63760e46eeaf1 : Rule (edge c457b5b1d416396f5) :=
  labelled_rule c457b5b1d416396f5 cb2226a29fd814fff c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    16 0 (by exact @cf260b803aae72223) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c92298e214d3ace6b : Universal (edge c8e090634c3e3b467) 12 :=
  by_window ([c1c421b72e80b5028, c68c2a2278c8895ec, c97a6d5b9691470e6] : List (Rule (edge c8e090634c3e3b467))).get 12 0 5 (by decide) (by decide)

def c585f2b54a908910e : Rule (edge c000877a4869e6c61) :=
  labelled_rule c000877a4869e6c61 c2d0468e1ee0af5cf c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @ca94efde2bd14b8cd) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem cb600129dadb8cf53 : Universal (edge cc531cd430a192b5d) 14 :=
  by_window ([c7e933df8f9326ac8, c0c20d128be42c76c] : List (Rule (edge cc531cd430a192b5d))).get 14 0 7 (by decide) (by decide)

theorem c65e550147de54f4e : Universal (edge c98a2d6070c4914dd) 17 :=
  combine_pieces c98a2d6070c4914dd c94a32a1f616cabde c318e866e782d32cc ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inr 0, .inr 1, .inl 10]).get
    17 2 (by exact @cbd4eb5e3bb324054) (by exact @cdc2b1b079392c4a9) (by decide) (by decide)

def cbf8141982cca77e0 : Rule (edge c28c2064db02515b8) :=
  labelled_rule c28c2064db02515b8 c451f84c58a25ed1e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @cce5595a354655db6) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c838da33da759ee92 : Rule (edge c1f452eea28d06712) :=
  labelled_rule c1f452eea28d06712 c506505ea77394bb5 c5f81bba22ab4a871 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 15 (by exact @c7227043c9b76d235) (by exact @c37a57e0b4fdd7bac) (by decide) (by decide)

def c87801363fa0d5c39 : Rule (edge c8fc2311e27f86c63) :=
  labelled_rule c8fc2311e27f86c63 ccc19e248fea836b0 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17]).get
    19 0 (by exact @c8ef58886dd58f2ce) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c538c7425bbdfd9ba : Rule (edge c9807b9b66ba22740) :=
  labelled_rule c9807b9b66ba22740 c506505ea77394bb5 c152534c1ae17280f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inr ()), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c15e9b8f8a8cc93c9) (by decide) (by decide)

def cb1f63e02aad87833 : Rule (edge c7058391c35b9409f) :=
  labelled_rule c7058391c35b9409f cfb9a7dac83d1f65e c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    17 0 (by exact @c59ccfd493d4aeba2) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c7a1c049247166a39 : Universal (edge c2a170f378c25928b) 14 :=
  by_window ([c9e600e67647e0779, c9900f0662d4f2f12, ce5fd532adb07ea8a] : List (Rule (edge c2a170f378c25928b))).get 14 0 7 (by decide) (by decide)

def c14e8198fc7b4dbcb : Rule (edge ce25d0ef2063939c2) :=
  labelled_rule ce25d0ef2063939c2 c6908af8c87dfe9b6 c8f5adcb3d66f1fd7 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inl 0, .inl 1, .inl 2, .inr (.inl 11)]).get
    4 19 (by exact @cad6b16d14ebaaee9) (by exact @cfbf6a6b495314d56) (by decide) (by decide)

def c5d854fdae070d5b3 : Rule (edge c441e9ce788a1acb1) :=
  labelled_rule c441e9ce788a1acb1 c37e4b8b24a1dd968 c506505ea77394bb5 ([.inl 0, .inr (.inr ()), .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16]).get
    18 0 (by exact @ce2c6b9500b55d636) (by exact @c7227043c9b76d235) (by decide) (by decide)

def c30e3db3f0a3272ab : Rule (edge c7e0b3e6cc3e2bd3b) :=
  labelled_rule c7e0b3e6cc3e2bd3b c4038fb9b25c265fd ca048244b7ba14aaf ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inl 3]).get
    4 11 (by exact @cc08c759421f57f75) (by exact @c0a18a0d018e730d1) (by decide) (by decide)

def c4c90d99954929435 : Rule (edge c62ac75b7d23f6f7b) :=
  labelled_rule c62ac75b7d23f6f7b c4038fb9b25c265fd c37358ff1a3c5152d ([.inr (.inl 0), .inr (.inl 1), .inr (.inr ()), .inl 0, .inl 1, .inl 2, .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inl 3]).get
    4 9 (by exact @cc08c759421f57f75) (by exact @c746bb6b312ab5ba6) (by decide) (by decide)

def c67808d65c1887eb3 : Rule (edge c62ac75b7d23f6f7b) :=
  labelled_rule c62ac75b7d23f6f7b c506505ea77394bb5 c28c175c971cf7529 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inr ()), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c5fdbb2fe55005933) (by decide) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

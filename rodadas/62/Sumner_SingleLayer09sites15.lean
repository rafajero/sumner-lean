import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x04
import Sumner_SingleLayer00x05
import Sumner_SingleLayer00x11
import Sumner_SingleLayer01x00
import Sumner_SingleLayer01x01
import Sumner_SingleLayer02x00
import Sumner_SingleLayer02x01
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x03
import Sumner_SingleLayer02x04
import Sumner_SingleLayer02x08
import Sumner_SingleLayer03x00
import Sumner_SingleLayer03x02
import Sumner_SingleLayer04x00
import Sumner_SingleLayer04x02
import Sumner_SingleLayer05x00
import Sumner_SingleLayer05x01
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

theorem c5bc99b9a78d8a449 : Universal (edge cce68eaa859e5a545) 18 :=
  by_window ([c60d4d731a06f6c84, cc7932e6843f46077, c373e42a78d8cd82a, cc2480750070bdc82] : List (Rule (edge cce68eaa859e5a545))).get 18 0 9 (by decide) (by decide)

def c9ad58f5b851050c0 : Rule (edge c7188d0d1ee60f961) :=
  labelled_rule c7188d0d1ee60f961 c506505ea77394bb5 cce68eaa859e5a545 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c5bc99b9a78d8a449) (by decide) (by decide)

theorem ca73850d8a1539a9a : Universal (edge c7188d0d1ee60f961) 22 :=
  by_window ([c51d894335573a6b7, cfccb31416ef2c67d, c9ad58f5b851050c0] : List (Rule (edge c7188d0d1ee60f961))).get 22 0 11 (by decide) (by decide)

def c197d6c4d17dd3101 : Rule (edge ca39c7470f3ce2bcb) :=
  labelled_rule ca39c7470f3ce2bcb c506505ea77394bb5 c7188d0d1ee60f961 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ca73850d8a1539a9a) (by decide) (by decide)

theorem cd997c798db3ae1c3 : Universal (edge ca39c7470f3ce2bcb) 25 :=
  by_window ([cd5fbe037fb1e4fe0, c197d6c4d17dd3101, cca3f7e9c9464151e] : List (Rule (edge ca39c7470f3ce2bcb))).get 25 0 12 (by decide) (by decide)

def c418e5e37b68f7c38 : Rule (edge c9cf4c5c71e9cc0c3) :=
  labelled_rule c9cf4c5c71e9cc0c3 c506505ea77394bb5 ca39c7470f3ce2bcb ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cd997c798db3ae1c3) (by decide) (by decide)

theorem c0abf442d6d5fb084 : Universal (edge c9cf4c5c71e9cc0c3) 29 :=
  by_window ([c0365152d3c6d6119, c418e5e37b68f7c38] : List (Rule (edge c9cf4c5c71e9cc0c3))).get 29 0 14 (by decide) (by decide)

theorem s3r0t0 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false 0 0) 29 :=
  SingleCatalog.placed _ c9cf4c5c71e9cc0c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0abf442d6d5fb084) (by decide)

theorem c77a5beaf66ef4c3a : Universal (edge c5d714b0abc185f45) 20 :=
  by_window ([c637352bf0bfc0f97, ced4e873d552e258d, c55028439814ab246, c6f67eff5559d3092] : List (Rule (edge c5d714b0abc185f45))).get 20 0 10 (by decide) (by decide)

def cc85f6689c20e2063 : Rule (edge cd72d28e52a20aaab) :=
  labelled_rule cd72d28e52a20aaab c506505ea77394bb5 c5d714b0abc185f45 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c77a5beaf66ef4c3a) (by decide) (by decide)

theorem ccb6bb659b60b3f71 : Universal (edge cd72d28e52a20aaab) 24 :=
  by_window ([c7408dba322883c6b, c3d8e5b4ca6820cb6, cc85f6689c20e2063] : List (Rule (edge cd72d28e52a20aaab))).get 24 0 12 (by decide) (by decide)

def c35730e8ef9f8901c : Rule (edge cff13203c316e7799) :=
  labelled_rule cff13203c316e7799 c506505ea77394bb5 cd72d28e52a20aaab ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ccb6bb659b60b3f71) (by decide) (by decide)

theorem c0167f2ab2f6c2227 : Universal (edge cff13203c316e7799) 27 :=
  ScoreSeed.by_scores ([cbb7b89634661263c, c3d956a0969139ae9, c35730e8ef9f8901c, cafd5a34fc606b761] : List (Rule (edge cff13203c316e7799))).get 27 10 13 (by decide) c9a1816735132147a

def cf0e297dceef624c2 : Rule (edge c886d85d2415a2ab5) :=
  labelled_rule c886d85d2415a2ab5 c506505ea77394bb5 cff13203c316e7799 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c0167f2ab2f6c2227) (by decide) (by decide)

theorem c087992c465a9aaab : Universal (edge c886d85d2415a2ab5) 31 :=
  by_window ([c70d467352d16e720, cf0e297dceef624c2, c518f048b9b6c5196] : List (Rule (edge c886d85d2415a2ab5))).get 31 0 15 (by decide) (by decide)

theorem s3r1t0 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false 1 0) 31 :=
  SingleCatalog.placed _ c886d85d2415a2ab5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c087992c465a9aaab) (by decide)

def c465e17c25fce6b9e : Rule (edge c812c23afef90f804) :=
  labelled_rule c812c23afef90f804 c506505ea77394bb5 c53340658fbe95e10 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cb27ab8c8ddcd1723) (by decide) (by decide)

def cb0519fa6dd2d0d1a : Rule (edge c812c23afef90f804) :=
  labelled_rule c812c23afef90f804 cbdc88c11698f3ac5 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inr (.inl 3), .inr (.inl 4)]).get
    17 5 (by exact @c51e332474b764234) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem ceb6348bf86d6bab0 : Universal (edge c812c23afef90f804) 29 :=
  ScoreSeed.by_scores ([cb8c5124ddcec9c5a, cec2f6b285e61c840, c6b7b4532350a4979, c465e17c25fce6b9e, cb0519fa6dd2d0d1a] : List (Rule (edge c812c23afef90f804))).get 29 12 14 (by decide) c1e0ab14748a67169

def c7711c8dfd827141d : Rule (edge cbd70fbecee764dce) :=
  labelled_rule cbd70fbecee764dce c506505ea77394bb5 c812c23afef90f804 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 29 (by exact @c7227043c9b76d235) (by exact @ceb6348bf86d6bab0) (by decide) (by decide)

def cf0c40b9e3b3ffd1d : Rule (edge cbd70fbecee764dce) :=
  labelled_rule cbd70fbecee764dce c79a76a240532e7f7 c23c160a343dda29e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3), .inr (.inl 4)]).get
    19 5 (by exact @c8d9af814dbc4882a) (by exact @c3eac7d81e22cfc6b) (by decide) (by decide)

theorem c6892d6cc3a2116bd : Universal (edge cbd70fbecee764dce) 33 :=
  ScoreSeed.by_scores ([cacdc5df35cc6c4ed, cde42b3ef55489ba2, c7711c8dfd827141d, c4a4f4a95135e2560, cf0c40b9e3b3ffd1d] : List (Rule (edge cbd70fbecee764dce))).get 33 14 16 (by decide) ca33c11cae2320680

theorem s3r2t0 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false 2 0) 33 :=
  SingleCatalog.placed _ cbd70fbecee764dce (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c6892d6cc3a2116bd) (by decide)

def c400aba2d63ef7899 : Rule (edge c50f14999308e8f3d) :=
  labelled_rule c50f14999308e8f3d c506505ea77394bb5 c686d776aa7ce9651 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 19 (by exact @c7227043c9b76d235) (by exact @c013a627af7d39410) (by decide) (by decide)

theorem c79e61df2ea900a9f : Universal (edge c50f14999308e8f3d) 20 :=
  ScoreSeed.by_scores ([c705befce8428c522, c9d855d15de5c9342, ca99a20b027c0e4ae, c80659ce89676b722, c400aba2d63ef7899] : List (Rule (edge c50f14999308e8f3d))).get 20 7 10 (by decide) cac68bf43969980d1

def c380f26cb39af1651 : Rule (edge ca389349b30294eab) :=
  labelled_rule ca389349b30294eab c506505ea77394bb5 c50f14999308e8f3d ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c79e61df2ea900a9f) (by decide) (by decide)

theorem c03a977cc3df15455 : Universal (edge ca389349b30294eab) 23 :=
  ScoreSeed.by_scores ([c2b741418978d6933, cfa7e538ee06fcd54, c395b96ce7728af97, cf44e496940661b5f, c380f26cb39af1651] : List (Rule (edge ca389349b30294eab))).get 23 9 11 (by decide) c3f2c00a2d1fa40d9

def c52064710c75e9db4 : Rule (edge cc53918ef55ab3b09) :=
  labelled_rule cc53918ef55ab3b09 c506505ea77394bb5 ca389349b30294eab ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c03a977cc3df15455) (by decide) (by decide)

theorem c587c6597384ab273 : Universal (edge cc53918ef55ab3b09) 25 :=
  ScoreSeed.by_scores ([c367090cb348fd0a6, c0f219ec9982b847e, c9adb0ce60385f588, cb84c69d59be87d07, c52064710c75e9db4] : List (Rule (edge cc53918ef55ab3b09))).get 25 9 12 (by decide) c0950e79445e16c6d

def cb395318cc3c0e769 : Rule (edge c60799db272d8f9ed) :=
  labelled_rule c60799db272d8f9ed c506505ea77394bb5 cc53918ef55ab3b09 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inr ()), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c587c6597384ab273) (by decide) (by decide)

theorem cc41cadf64b93216d : Universal (edge c60799db272d8f9ed) 31 :=
  by_window ([c20f3198a52724714, cb395318cc3c0e769] : List (Rule (edge c60799db272d8f9ed))).get 31 0 14 (by decide) (by decide)

theorem s3r0t1 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false 0 1) 31 :=
  SingleCatalog.placed _ c60799db272d8f9ed (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @cc41cadf64b93216d) (by decide)

theorem ccbfc650edacec12a : Universal (edge c63b63f5114f0fa76) 24 :=
  ScoreSeed.by_scores ([cb1c00572978f44a3, c527f4051491d37b2, cc326e5046b3778bb, cfd4b3e89bef00ca2, c6fba5a380613c653] : List (Rule (edge c63b63f5114f0fa76))).get 24 10 12 (by decide) (PortOrder.turn_middle (D:=edge c63b63f5114f0fa76) (E:=edge c44d93d9471cfe48c) (by decide) c09f9ca60b1373ada (by decide))

def c1a1c92919cbdfab1 : Rule (edge c23fa343234a586ef) :=
  labelled_rule c23fa343234a586ef c506505ea77394bb5 c63b63f5114f0fa76 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ccbfc650edacec12a) (by decide) (by decide)

theorem c5b685e08d926fbd7 : Universal (edge c4df6fbfa7a4ae599) 17 :=
  combine_pieces c4df6fbfa7a4ae599 cbdc88c11698f3ac5 c4781a4657d72e7b6 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inr 0]).get
    17 1 (by exact @c51e332474b764234) (by exact @cd06fbaed28e3fe49) (by decide) (by decide)

def c8ff639bc67691ac0 : Rule (edge c23fa343234a586ef) :=
  labelled_rule c23fa343234a586ef c4df6fbfa7a4ae599 c4038fb9b25c265fd ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inr (.inl 3)]).get
    17 4 (by exact @c5b685e08d926fbd7) (by exact @cc08c759421f57f75) (by decide) (by decide)

theorem c2999f73403a2445e : Universal (edge c23fa343234a586ef) 27 :=
  ScoreSeed.by_scores ([caa7f84282ec20e22, c9a4d5c5565961ae5, cd4e4687e1482b023, c1a1c92919cbdfab1, c8ff639bc67691ac0] : List (Rule (edge c23fa343234a586ef))).get 27 10 14 (by decide) (PortOrder.turn_middle (D:=edge c23fa343234a586ef) (E:=edge c0720d653dc910351) (by decide) c4b14d41267bf11ec (by decide))

def c54c7f4b771156a01 : Rule (edge c4e43f379ba8e20bc) :=
  labelled_rule c4e43f379ba8e20bc c506505ea77394bb5 c23fa343234a586ef ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 27 (by exact @c7227043c9b76d235) (by exact @c2999f73403a2445e) (by decide) (by decide)

theorem ce4bd8ff1a0854c0d : Universal (edge c4e43f379ba8e20bc) 33 :=
  by_window ([c16749d45eb2c2360, c54c7f4b771156a01] : List (Rule (edge c4e43f379ba8e20bc))).get 33 0 16 (by decide) (by decide)

theorem s3r1t1 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false 1 1) 33 :=
  SingleCatalog.placed _ c4e43f379ba8e20bc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @ce4bd8ff1a0854c0d) (by decide)

theorem s3proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false r t)
    (29+2*r+2*t+s3cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 8 false r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s3cost r t)
  unfold s3cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s3r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s3r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s3r2t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s3r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s3r1t1 R ht
  exact s3tail r t _ (by omega) (by omega) R ht

noncomputable def s3 : SingleCatalog.Site :=
  ⟨"c16-028354067",c9cf4c5c71e9cc0c3,8,false,s3cost,1,s3cap,fun r t => by exact @s3proved r t⟩

theorem cd26317902ff242a5 : Universal (edge c269d36499d68ad80) 28 :=
  by_window ([c581650e7935455f0, c97dd1d0bbefac496] : List (Rule (edge c269d36499d68ad80))).get 28 0 12 (by decide) (by decide)

theorem s4pruned (j e : ℕ) (small : 12+j<17) (enough : s4coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c38483c55391eeabe) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5d7999ce820b82ae (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c77db081b8c436dac) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c801034137f2e54f9 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c18a7a8cc4bebcf4f) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c269d36499d68ad80 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cd26317902ff242a5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c24e01f24fd6dc593 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c17ee3fffe1e74f7b) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cd1f29d68afcdc436 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @cb75a92c24be42548) (by omega)

theorem s4tail (r t e : ℕ) (degree : 2≤r+2*t+e) (core : s4coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9cf4c5c71e9cc0c3)) (p:=12) (edge c38483c55391eeabe) {0} 3 ⟨s4labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=17) (a:=3+r) (extra:=e) (edge c38483c55391eeabe) {0} (by exact @c69cb0989800dc62b)
    (by omega) (by decide) (fun h => by exact @s4pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s4r0t0 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c9cf4c5c71e9cc0c3 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c0abf442d6d5fb084) (by decide)

theorem cf9ae78c4ba3bac25 : Universal (edge c62d073e62b193a3f) 22 :=
  by_window ([c5904a91494c0abb5, c11b8c1e8a2806154, c4aade72b9d79266f, cc6af05176412b81a] : List (Rule (edge c62d073e62b193a3f))).get 22 0 11 (by decide) (by decide)

def c7d78ebdfc484e155 : Rule (edge cb6675d776e2fcb75) :=
  labelled_rule cb6675d776e2fcb75 c506505ea77394bb5 c62d073e62b193a3f ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cf9ae78c4ba3bac25) (by decide) (by decide)

theorem cd71808409318e7c0 : Universal (edge cb6675d776e2fcb75) 25 :=
  by_window ([c426105b85593b932, cea513c24ec979be1, c7d78ebdfc484e155] : List (Rule (edge cb6675d776e2fcb75))).get 25 0 12 (by decide) (by decide)

def c2bec3d11e7cf8ba7 : Rule (edge c136b05e4d1941a96) :=
  labelled_rule c136b05e4d1941a96 c506505ea77394bb5 cb6675d776e2fcb75 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inr ()), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cd71808409318e7c0) (by decide) (by decide)

theorem c5ac524af7803ced4 : Universal (edge c136b05e4d1941a96) 31 :=
  by_window ([c43c9c5071413f126, c2bec3d11e7cf8ba7, c674c4bfbaf0c3f16] : List (Rule (edge c136b05e4d1941a96))).get 31 0 13 (by decide) (by decide)

theorem s4r1t0 : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c136b05e4d1941a96 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c5ac524af7803ced4) (by decide)

theorem s4proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 12 true r t)
    (29+2*r+2*t+s4cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9cf4c5c71e9cc0c3) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s4cost r t)
  unfold s4cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s4r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s4r1t0 R ht
  exact s4tail r t _ (by omega) (by omega) R ht

noncomputable def s4 : SingleCatalog.Site :=
  ⟨"c16-028354067",c9cf4c5c71e9cc0c3,12,true,s4cost,0,s4cap,fun r t => by exact @s4proved r t⟩

theorem s15r6t0 : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true 6 0) 41 :=
  SingleCatalog.placed _ ce4b1d279fc56f84a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @ccdb9d416c153fdb3) (by decide)

theorem s15proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true r t)
    (29+2*r+2*t+s15cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c7738d53ab22aa331) 10 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s15cost r t)
  unfold s15cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s15r0t3 R ht
  exact s15tail r t _ (by omega) (by omega) R ht

noncomputable def s15 : SingleCatalog.Site :=
  ⟨"c16-028560456",c7738d53ab22aa331,10,true,s15cost,0,s15cap,fun r t => by exact @s15proved r t⟩

theorem s37pruned (j e : ℕ) (small : 12+j<22) (enough : s37coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c2d6961b5c239b585) {2} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c4dfecaf4753da1ed (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c4dd0d28d170558dd) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0d96cd11d5d134af (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cdf1b58cc386dfb85) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3520d49e72c04961 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @ce5dfd47348d02252) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c60d1dc23f539567a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c3ef98615f2c0cb94) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c6e58bf6703caf622 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c3d38807d2386cbd9) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0a48e5326d6a6a5b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c01ab4201190a112a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c04c46c2f933031cd (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c4d928f8f1e2b4efb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ ca4c8f11c9f8e02e1 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @ca19c0cbe8b7f87aa) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c83628180a25f31f7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5a25a22431b93000) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5d58751e2af3cd45 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c8f3f9e6a177f10cc) (by omega)

theorem s37tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s37coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c01fd8ededcf384ec)) (p:=3) (edge c2d6961b5c239b585) {2} 3 ⟨s37labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c2d6961b5c239b585) {2} (by exact @c526d44a8f70edf08)
    (by omega) (by decide) (fun h => by exact @s37pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({2} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s37r4t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 4 0) 37 :=
  SingleCatalog.placed _ cb2615258f37055a9 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c0ba78d79f04fddbe) (by decide)

theorem c5527fac478c2e5ef : Universal (edge c1dc70099777bb58c) 39 :=
  ScoreSeed.by_scores ([c2d62886f4afa42c2, cd482c33e27bf61b4, c8063d8f2abb3ff43] : List (Rule (edge c1dc70099777bb58c))).get 39 17 21 (by decide) (PortOrder.turn_middle (D:=edge c1dc70099777bb58c) (E:=edge c16a6cafb3fb3325b) (by decide) c164c354d4fa8c249 (by decide))

theorem s37r5t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 5 0) 39 :=
  SingleCatalog.placed _ c1dc70099777bb58c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c5527fac478c2e5ef) (by decide)

theorem c2621490f966a2493 : Universal (edge c247328d8d546a923) 23 :=
  combine_pieces c247328d8d546a923 c853f10b8127efa22 ca6e8a3614f245724 ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 6, .inr 7, .inr 8, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    20 11 (by exact @cd5499aeca367c922) (by exact @c68464053bd157197) (by decide) (by decide)

def c84973ec7323142f2 : Rule (edge c4cb480ca48370afe) :=
  labelled_rule c4cb480ca48370afe c247328d8d546a923 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19, .inl 20]).get
    23 0 (by exact @c2621490f966a2493) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c90c79122a07fdb11 : Universal (edge c4cb480ca48370afe) 41 :=
  ScoreSeed.by_scores ([c84973ec7323142f2, c456d49e1e2afdcd9, caa4a6fe9b97f9ea9] : List (Rule (edge c4cb480ca48370afe))).get 41 18 21 (by decide) (PortOrder.turn_middle (D:=edge c4cb480ca48370afe) (E:=edge c47f4ac6fa3cda6c4) (by decide) c08bc863682dbf83b (by decide))

theorem s37r6t0 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 6 0) 41 :=
  SingleCatalog.placed _ c4cb480ca48370afe (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @c90c79122a07fdb11) (by decide)

def ca087433189339811 : Rule (edge caafd38a4ee4edf59) :=
  labelled_rule caafd38a4ee4edf59 c506505ea77394bb5 c0ff7336f9a97e868 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @ccb6730bf2e5b5fe2) (by decide) (by decide)

theorem c5139dd81e7b9b04c : Universal (edge caafd38a4ee4edf59) 33 :=
  ScoreSeed.by_scores ([c34127e0d125b13e0, ca087433189339811] : List (Rule (edge caafd38a4ee4edf59))).get 33 14 19 (by decide) c84b56c44e98d0fdb

theorem s37r1t1 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 1 1) 33 :=
  SingleCatalog.placed _ caafd38a4ee4edf59 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @c5139dd81e7b9b04c) (by decide)

theorem s37r3t1 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 3 1) 37 :=
  SingleCatalog.placed _ c2d1a31d7ade59762 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @c7825d8f3c6482409) (by decide)

def c337de0b268f0236c : Rule (edge c6a104a79f1334dee) :=
  labelled_rule c6a104a79f1334dee c6981f90998c68784 c506505ea77394bb5 ([.inr (.inr ()), .inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15, .inl 16, .inl 17, .inl 18, .inl 19]).get
    22 0 (by exact @cf55b2ee84c182a3a) (by exact @c7227043c9b76d235) (by decide) (by decide)

theorem c83ae6b421433846b : Universal (edge c6a104a79f1334dee) 39 :=
  ScoreSeed.by_scores ([c337de0b268f0236c, cf5c31fc9797ace12, c06b1f6fd2f1ef009] : List (Rule (edge c6a104a79f1334dee))).get 39 17 21 (by decide) cd9c9c2eb196cb6fe

theorem s37r4t1 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 4 1) 39 :=
  SingleCatalog.placed _ c6a104a79f1334dee (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c83ae6b421433846b) (by decide)

theorem s37r2t2 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 2 2) 37 :=
  SingleCatalog.placed _ c9969e3f533dd1769 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @cb340f815fad2cb01) (by decide)

def cc5ff983064aadb8b : Rule (edge c0f41c4ba3246f238) :=
  labelled_rule c0f41c4ba3246f238 c506505ea77394bb5 c0919155b51113142 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inr ()), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 21 (by exact @c7227043c9b76d235) (by exact @c26daa4ac112a28ed) (by decide) (by decide)

theorem c8209b7f7d8c4b03b : Universal (edge c0f41c4ba3246f238) 35 :=
  ScoreSeed.by_scores ([cc0e665552eb71778, cc5ff983064aadb8b] : List (Rule (edge c0f41c4ba3246f238))).get 35 15 20 (by decide) caffd98a206630d02

theorem s37r0t3 : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true 0 3) 35 :=
  SingleCatalog.placed _ c0f41c4ba3246f238 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c8209b7f7d8c4b03b) (by decide)

theorem s37proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true r t)
    (29+2*r+2*t+s37cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c01fd8ededcf384ec) 3 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s37cost r t)
  unfold s37cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s37r0t3 R ht
  exact s37tail r t _ (by omega) (by omega) R ht

noncomputable def s37 : SingleCatalog.Site :=
  ⟨"c16-118500068",c01fd8ededcf384ec,3,true,s37cost,1,s37cap,fun r t => by exact @s37proved r t⟩

theorem s44pruned (j e : ℕ) (small : 12+j<22) (enough : s44coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c887a61ff125d5d62) {11} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c31f6c43463d4301a (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c9030f070895ce147) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c42a968e0b27f30f5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @cd0e510d5953edca5) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c52792b57f35a8a10 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cb836f5ea6e15d6a4) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c8fae1a8704e583b8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c8b9d6d6e10656c7d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cae69a0da664992af (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c7e10ba748b5a67bb) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c70a0600ffe141c10 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @c6205af26cbc40e15) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c95071e90d24532f4 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c9721f3f745f2d3db) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c7e78d8bbb82775c6 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c863a1a98488d5f7a) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cf2756059c80710c7 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c085e47eb5277fe6d) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c0829eaa691e841b8 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19, 20, 21]).get) false (by decide) (by decide) (by exact @cd314d4098a03a606) (by omega)

theorem s44tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s44coreCost t≤e) :
    Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge cbffe651c65305c80)) (p:=12) (edge c887a61ff125d5d62) {11} 3 ⟨s44labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c887a61ff125d5d62) {11} (by exact @c970a5ae0c2127b13)
    (by omega) (by decide) (fun h => by exact @s44pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s44r0t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 0 0) 29 :=
  SingleCatalog.placed _ cbffe651c65305c80 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @c858b27cbf054475e) (by decide)

theorem s44r1t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c63a7a7fe04763530 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c678484b9053f6429) (by decide)

theorem s44r2t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c5a1bdab3c000badf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @c30835af6b6890abf) (by decide)

theorem s44r3t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c47d7fbb75a0e591c (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c80b23c3dae29e859) (by decide)

def c4d2d6841b8dc4714 : Rule (edge ce28eed2a9cb5abec) :=
  labelled_rule ce28eed2a9cb5abec c506505ea77394bb5 cfbf69b5202b5b332 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @cbf7db7d1583dc7c9) (by decide) (by decide)

theorem cfd9f6b567a43baf4 : Universal (edge ce28eed2a9cb5abec) 37 :=
  ScoreSeed.by_scores ([cc3b907a2458b75f8, c4d2d6841b8dc4714, cf4254eae07e28c9f] : List (Rule (edge ce28eed2a9cb5abec))).get 37 16 19 (by decide) (PortOrder.turn_middle (D:=edge ce28eed2a9cb5abec) (E:=edge ca0f36c6f4d25b048) (by decide) c54930caf14c6f2ba (by decide))

theorem s44r4t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 4 0) 37 :=
  SingleCatalog.placed _ ce28eed2a9cb5abec (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @cfd9f6b567a43baf4) (by decide)

theorem cea450c6999f3d4a1 : Universal (edge c135122414c0f87f2) 26 :=
  combine_pieces c135122414c0f87f2 c0180fcdb6ed7c552 ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 6 (by exact @cf50fccce000dcbfe) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def ca94f9e52bf6d547e : Rule (edge cef8109d42738e4fa) :=
  labelled_rule cef8109d42738e4fa c506505ea77394bb5 c135122414c0f87f2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @cea450c6999f3d4a1) (by decide) (by decide)

theorem c145ec9bc7252727b : Universal (edge cef8109d42738e4fa) 39 :=
  ScoreSeed.by_scores ([cbb225996831a0bdd, ca94f9e52bf6d547e, cd3ce61979d7176ca, caedfe2cce74c535d] : List (Rule (edge cef8109d42738e4fa))).get 39 17 19 (by decide) c2e3acfa826b57742

theorem s44r5t0 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 5 0) 39 :=
  SingleCatalog.placed _ cef8109d42738e4fa (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c145ec9bc7252727b) (by decide)

theorem s44r0t1 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c247b355a39334604 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c259b0b9ca0ff3358) (by decide)

theorem s44r1t1 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c5ec20cd77f955ddf (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cae6693918d9e21b8) (by decide)

theorem s44r2t1 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c8cd944132c1627ab (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @c21b2e73897972989) (by decide)

def c49090a63003ca760 : Rule (edge c8152fc31e54a6fcc) :=
  labelled_rule c8152fc31e54a6fcc c506505ea77394bb5 c684650f79d9fe958 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @cfea6bb76b074a334) (by decide) (by decide)

theorem cb9b9cc90fd000a2c : Universal (edge c8152fc31e54a6fcc) 37 :=
  ScoreSeed.by_scores ([cd86a6e906671e39e, c49090a63003ca760, cc15a9e6faaceebfe] : List (Rule (edge c8152fc31e54a6fcc))).get 37 16 19 (by decide) cd9d66f167b019017

theorem s44r3t1 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c8152fc31e54a6fcc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cb9b9cc90fd000a2c) (by decide)

theorem ced5ec6bcfcbb44d6 : Universal (edge c93343de9d1a4289a) 25 :=
  by_window ([c3eb2004169688e8d, cdc8579eceaa4c44f] : List (Rule (edge c93343de9d1a4289a))).get 25 0 12 (by decide) (by decide)

theorem cc1d0331a6516db85 : Universal (edge ce8a37d275ee31377) 25 :=
  combine_pieces ce8a37d275ee31377 c93343de9d1a4289a ca7041f2c8a3cbc40 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 6 (by exact @ced5ec6bcfcbb44d6) (by exact @c7ef576e8d13563da) (by decide) (by decide)

def ce6e64c8cf7fbf167 : Rule (edge c01c3a1b0a1d2bc1f) :=
  labelled_rule c01c3a1b0a1d2bc1f c506505ea77394bb5 ce8a37d275ee31377 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @cc1d0331a6516db85) (by decide) (by decide)

theorem c458f2aee4a8eb339 : Universal (edge c01c3a1b0a1d2bc1f) 39 :=
  ScoreSeed.by_scores ([cf54f83aa7fdc60d7, ce6e64c8cf7fbf167, c2d9e84b306d3b252, c031aa37d6bd08021] : List (Rule (edge c01c3a1b0a1d2bc1f))).get 39 17 19 (by decide) c77ac37493b55e48a

theorem s44r4t1 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c01c3a1b0a1d2bc1f (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c458f2aee4a8eb339) (by decide)

theorem ca6eadbd5624fd4bf : Universal (edge cad6bd82336be7b9e) 33 :=
  ScoreSeed.by_scores ([c4da4924bef6a9b0e, c74f2ad3aed472475] : List (Rule (edge cad6bd82336be7b9e))).get 33 14 18 (by decide) c8d8247e069755c46

theorem s44r0t2 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 0 2) 33 :=
  SingleCatalog.placed _ cad6bd82336be7b9e (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([]).get) false (by decide) (by decide) (by exact @ca6eadbd5624fd4bf) (by decide)

theorem cc2acd547ea3738cb : Universal (edge c68c1fa8ef110527b) 35 :=
  ScoreSeed.by_scores ([ce88635dd08b9c6e9, c0ee2e424a2485477] : List (Rule (edge c68c1fa8ef110527b))).get 35 15 19 (by decide) cf875a6c0bf0bbde9

theorem s44r1t2 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 1 2) 35 :=
  SingleCatalog.placed _ c68c1fa8ef110527b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @cc2acd547ea3738cb) (by decide)

def c524d167682346767 : Rule (edge c4539a163751a2e67) :=
  labelled_rule c4539a163751a2e67 c506505ea77394bb5 cb836a3b73ef362bd ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @ceba733248bcb29db) (by decide) (by decide)

theorem c17345e24578f0a04 : Universal (edge c4539a163751a2e67) 37 :=
  ScoreSeed.by_scores ([c6966d6cd8dadf9ac, c524d167682346767, c8fdd57eb7a5a72d2] : List (Rule (edge c4539a163751a2e67))).get 37 16 19 (by decide) ca9fe1c18315b6c8f

theorem s44r2t2 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c4539a163751a2e67 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c17345e24578f0a04) (by decide)

def c207bece4f81e7803 : Rule (edge c0562c632031a796a) :=
  labelled_rule c0562c632031a796a c506505ea77394bb5 c9428763be97c3062 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inr ()), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @c8b3abd59054f1af1) (by decide) (by decide)

theorem cbb7bdc76c98272bb : Universal (edge c0562c632031a796a) 35 :=
  ScoreSeed.by_scores ([c61be8e25e080e906, c207bece4f81e7803] : List (Rule (edge c0562c632031a796a))).get 35 15 19 (by decide) c81d3a2e3841ed6be

theorem s44r0t3 : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c0562c632031a796a (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @cbb7bdc76c98272bb) (by decide)

theorem s44proved (r t : ℕ) : Universal (PendantPivot.Growth (edge cbffe651c65305c80) 12 true r t)
    (29+2*r+2*t+s44cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge cbffe651c65305c80) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s44cost r t)
  unfold s44cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s44r0t3 R ht
  exact s44tail r t _ (by omega) (by omega) R ht

noncomputable def s44 : SingleCatalog.Site :=
  ⟨"c16-125423846",cbffe651c65305c80,12,true,s44cost,0,s44cap,fun r t => by exact @s44proved r t⟩

theorem s47tail (r t e : ℕ) (degree : 7≤r+2*t+e) (core : s47coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c1db5260a2eb2f324)) (p:=12) (edge c8e5cb27eda418e17) {11} 3 ⟨s47labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=22) (a:=3+r) (extra:=e) (edge c8e5cb27eda418e17) {11} (by exact @c23a0c2ad1adc3052)
    (by omega) (by decide) (fun h => by exact @s47pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({11} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem ce648a820b7288f34 : Universal (edge c1db5260a2eb2f324) 29 :=
  ScoreSeed.by_scores ([c1fd809797b613fc4, c8e4332faf3491697] : List (Rule (edge c1db5260a2eb2f324))).get 29 12 17 (by decide) (PortOrder.turn_middle (D:=edge c1db5260a2eb2f324) (E:=edge ccedb65a3466f958b) (by decide) c9164976e2e0147cf (by decide))

theorem s47r0t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 0 0) 29 :=
  SingleCatalog.placed _ c1db5260a2eb2f324 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([]).get) false (by decide) (by decide) (by exact @ce648a820b7288f34) (by decide)

theorem s47r1t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 1 0) 31 :=
  SingleCatalog.placed _ c8fcb97eddc4804ef (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16]).get) false (by decide) (by decide) (by exact @c3e8d3702b4e690fd) (by decide)

theorem s47r2t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 2 0) 33 :=
  SingleCatalog.placed _ c5ea27d485351941d (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17]).get) false (by decide) (by decide) (by exact @cc08945f79eb99a85) (by decide)

theorem s47r3t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 3 0) 35 :=
  SingleCatalog.placed _ c4ebc20a1bb261d4b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18]).get) false (by decide) (by decide) (by exact @c7a06eda05edf3fe2) (by decide)

def c1e2414e1383a5c6f : Rule (edge c7a7fcf4b5004c588) :=
  labelled_rule c7a7fcf4b5004c588 c506505ea77394bb5 c47e3052c7ec0c3d2 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @ced347d986b854796) (by decide) (by decide)

theorem c153a3161e088fcbb : Universal (edge c7a7fcf4b5004c588) 37 :=
  ScoreSeed.by_scores ([ccfdea94863da0018, c1e2414e1383a5c6f, c9574036d1b8542d2, c2d6add2e21b52d8f] : List (Rule (edge c7a7fcf4b5004c588))).get 37 15 19 (by decide) (PortOrder.turn_middle (D:=edge c7a7fcf4b5004c588) (E:=edge c9a351ef679640368) (by decide) ca3e32d677b513aa5 (by decide))

theorem s47r4t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 4 0) 37 :=
  SingleCatalog.placed _ c7a7fcf4b5004c588 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c153a3161e088fcbb) (by decide)

theorem c361591d1e43acef5 : Universal (edge c77f32d1463e905d3) 26 :=
  combine_pieces c77f32d1463e905d3 c0180fcdb6ed7c552 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    26 6 (by exact @cf50fccce000dcbfe) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c7a630460f2c68b52 : Rule (edge c268229b1102453a8) :=
  labelled_rule c268229b1102453a8 c506505ea77394bb5 c77f32d1463e905d3 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 26 (by exact @c7227043c9b76d235) (by exact @c361591d1e43acef5) (by decide) (by decide)

theorem c90faaaea57ca76ef : Universal (edge c268229b1102453a8) 39 :=
  ScoreSeed.by_scores ([ce6e2ddaaf823a2d3, c7a630460f2c68b52, c8a9b0dca8aedfe87, cd3287bf5f9e2cfc4] : List (Rule (edge c268229b1102453a8))).get 39 16 19 (by decide) c3589a44521a8def6

theorem s47r5t0 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 5 0) 39 :=
  SingleCatalog.placed _ c268229b1102453a8 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([]).get) ([16, 17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @c90faaaea57ca76ef) (by decide)

theorem c37df926933ddb62e : Universal (edge c2d567a068e8902f8) 18 :=
  combine_pieces c2d567a068e8902f8 cabbaf58c32b4d76e caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11]).get
    18 6 (by exact @c6ed8f339f3e8e57a) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def cc560552aff01e532 : Rule (edge c816c5cb017b4a8cd) :=
  labelled_rule c816c5cb017b4a8cd c506505ea77394bb5 c2d567a068e8902f8 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @c37df926933ddb62e) (by decide) (by decide)

theorem c82e606ab95ea3b34 : Universal (edge c816c5cb017b4a8cd) 31 :=
  ScoreSeed.by_scores ([cc560552aff01e532, c5075c7e214fc917a] : List (Rule (edge c816c5cb017b4a8cd))).get 31 12 17 (by decide) (PortOrder.turn_middle (D:=edge c816c5cb017b4a8cd) (E:=edge c5c49f1438a23a0c8) (by decide) c6ab8e7e3baf3e4bc (by decide))

theorem s47r0t1 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 0 1) 31 :=
  SingleCatalog.placed _ c816c5cb017b4a8cd (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([]).get) false (by decide) (by decide) (by exact @c82e606ab95ea3b34) (by decide)

def ce06935104f47cde0 : Rule (edge c40a1b94981414648) :=
  labelled_rule c40a1b94981414648 c506505ea77394bb5 cee26e64770378a16 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16)]).get
    0 20 (by exact @c7227043c9b76d235) (by exact @cd5307545ae95d331) (by decide) (by decide)

theorem cfd7d64f9c812a0c0 : Universal (edge c40a1b94981414648) 33 :=
  ScoreSeed.by_scores ([c041c5e78ea4f94d8, ce06935104f47cde0] : List (Rule (edge c40a1b94981414648))).get 33 13 19 (by decide) cf58a8e58e8e5f972

theorem s47r1t1 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 1 1) 33 :=
  SingleCatalog.placed _ c40a1b94981414648 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17]).get) false (by decide) (by decide) (by exact @cfd7d64f9c812a0c0) (by decide)

def c0f81034d35a233df : Rule (edge c8c4a288427b56956) :=
  labelled_rule c8c4a288427b56956 c506505ea77394bb5 ca4e8cf53fd1b792f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c6d2ef8f73b4ee3eb) (by decide) (by decide)

theorem cea180fbfcd1f3a3f : Universal (edge c8c4a288427b56956) 35 :=
  ScoreSeed.by_scores ([c67c9c2db5bb284fe, c0f81034d35a233df, c9354cdb0fa13f16a] : List (Rule (edge c8c4a288427b56956))).get 35 14 19 (by decide) c1fad710ddcbb7ebb

theorem s47r2t1 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 2 1) 35 :=
  SingleCatalog.placed _ c8c4a288427b56956 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18]).get) false (by decide) (by decide) (by exact @cea180fbfcd1f3a3f) (by decide)

def c21d948ecd63058fd : Rule (edge c02a91e5599c1292b) :=
  labelled_rule c02a91e5599c1292b c506505ea77394bb5 c23c368aa5e03927d ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 24 (by exact @c7227043c9b76d235) (by exact @c10a71820c021856e) (by decide) (by decide)

theorem cb31a23a3589391d9 : Universal (edge c02a91e5599c1292b) 37 :=
  ScoreSeed.by_scores ([c8122a03503f33e9b, c21d948ecd63058fd, cc6ba1ae108ebf750] : List (Rule (edge c02a91e5599c1292b))).get 37 15 19 (by decide) c77fc3622328a4114

theorem s47r3t1 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 3 1) 37 :=
  SingleCatalog.placed _ c02a91e5599c1292b (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19]).get) false (by decide) (by decide) (by exact @cb31a23a3589391d9) (by decide)

theorem c864ce37f11caac8c : Universal (edge c21789bc5d599a83f) 25 :=
  combine_pieces c21789bc5d599a83f c93343de9d1a4289a caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]).get
    25 6 (by exact @ced5ec6bcfcbb44d6) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c53e50941e363a5a0 : Rule (edge c0d3ce386c53cb1bc) :=
  labelled_rule c0d3ce386c53cb1bc c506505ea77394bb5 c21789bc5d599a83f ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18), .inr (.inl 19)]).get
    0 25 (by exact @c7227043c9b76d235) (by exact @c864ce37f11caac8c) (by decide) (by decide)

theorem cbb42c283624117b1 : Universal (edge c0d3ce386c53cb1bc) 39 :=
  ScoreSeed.by_scores ([c789c74e6b62a302b, c53e50941e363a5a0, c2eaddd96a3551d77, cbfa1ad03c04b2954] : List (Rule (edge c0d3ce386c53cb1bc))).get 39 16 19 (by decide) c6c44a650f24d7f56

theorem s47r4t1 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 4 1) 39 :=
  SingleCatalog.placed _ c0d3ce386c53cb1bc (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16]).get) ([17, 18, 19, 20]).get) false (by decide) (by decide) (by exact @cbb42c283624117b1) (by decide)

def c3ff7472f8cf0b8e7 : Rule (edge cd78b038c7d80cdc5) :=
  labelled_rule cd78b038c7d80cdc5 c506505ea77394bb5 c7fa370b149390c34 ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c21a09146f9de5deb) (by decide) (by decide)

theorem ca7156f1a04ddbc53 : Universal (edge cd78b038c7d80cdc5) 35 :=
  ScoreSeed.by_scores ([c6f0fccb8ea4ff39a, c3ff7472f8cf0b8e7, cd7f1865c6f74a871] : List (Rule (edge cd78b038c7d80cdc5))).get 35 14 19 (by decide) c67012c89caee4b3b

theorem s47r1t2 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 1 2) 35 :=
  SingleCatalog.placed _ cd78b038c7d80cdc5 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18]).get) false (by decide) (by decide) (by exact @ca7156f1a04ddbc53) (by decide)

theorem c276ac2501a2301aa : Universal (edge c51d3dbee3c8f7a3e) 23 :=
  combine_pieces c51d3dbee3c8f7a3e c3f0ef14818b3e1b9 caa9b670edd814cb1 ([.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10, .inl 11, .inl 12, .inl 13, .inl 14]).get
    23 6 (by exact @c3e93fc7ddf9e866b) (by exact @c834a1ebfbea65086) (by decide) (by decide)

def c2593b65173fd6cae : Rule (edge c1e711aa4f8632698) :=
  labelled_rule c1e711aa4f8632698 c506505ea77394bb5 c51d3dbee3c8f7a3e ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17), .inr (.inl 18)]).get
    0 23 (by exact @c7227043c9b76d235) (by exact @c276ac2501a2301aa) (by decide) (by decide)

theorem c69a56b39b042573b : Universal (edge c1e711aa4f8632698) 37 :=
  ScoreSeed.by_scores ([c695e32f299115dcb, c2593b65173fd6cae, c66bb09cdfcc43dc9] : List (Rule (edge c1e711aa4f8632698))).get 37 15 19 (by decide) c0d4df28b8d4e045e

theorem s47r2t2 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 2 2) 37 :=
  SingleCatalog.placed _ c1e711aa4f8632698 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17]).get) ([18, 19]).get) false (by decide) (by decide) (by exact @c69a56b39b042573b) (by decide)

def c6b2b91343d8db97c : Rule (edge c8607c72861179502) :=
  labelled_rule c8607c72861179502 c506505ea77394bb5 c60dcc3cc187ed25b ([.inr (.inl 0), .inr (.inr ()), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12), .inr (.inl 13), .inr (.inl 14), .inr (.inl 15), .inr (.inl 16), .inr (.inl 17)]).get
    0 22 (by exact @c7227043c9b76d235) (by exact @c227867212fde3f63) (by decide) (by decide)

theorem c1326608e70a1cca2 : Universal (edge c8607c72861179502) 35 :=
  ScoreSeed.by_scores ([cced1f74a76c56ac8, c6b2b91343d8db97c, cd0ff5a8e7557e551] : List (Rule (edge c8607c72861179502))).get 35 14 19 (by decide) c71ce7391a8421b00

theorem s47r0t3 : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true 0 3) 35 :=
  SingleCatalog.placed _ c8607c72861179502 (Sum.elim (Sum.elim ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).get ([16, 17, 18]).get) ([]).get) false (by decide) (by decide) (by exact @c1326608e70a1cca2) (by decide)

theorem s47proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true r t)
    (29+2*r+2*t+s47cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c1db5260a2eb2f324) 12 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s47cost r t)
  unfold s47cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r4t0 R ht
  refine pick (r=5 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r5t0 R ht
  refine pick (r=6 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r6t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r2t1 R ht
  refine pick (r=3 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r3t1 R ht
  refine pick (r=4 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r4t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r0t2 R ht
  refine pick (r=1 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r1t2 R ht
  refine pick (r=2 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r2t2 R ht
  refine pick (r=0 ∧ t=3) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s47r0t3 R ht
  exact s47tail r t _ (by omega) (by omega) R ht

noncomputable def s47 : SingleCatalog.Site :=
  ⟨"c16-125423974",c1db5260a2eb2f324,12,true,s47cost,1,s47cap,fun r t => by exact @s47proved r t⟩

theorem s89pruned (j e : ℕ) (small : 12+j<20) (enough : s89coreCost j≤e) :
    Universal (PendantPivot.Forward (edge c4d4e49288a009e13) {0} j) (2*(12+j)+e) := by
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c55a8ac3e0118c94b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([]).get) false (by decide) (by decide) (by exact @c2c0e25ce80b52fe1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cc21350d98631b6bc (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13]).get) false (by decide) (by decide) (by exact @c0cd20fa91f0babe7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c82d78c6da91e6013 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14]).get) false (by decide) (by decide) (by exact @cc2d357cb035abcf1) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c5f98489dcb459391 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15]).get) false (by decide) (by decide) (by exact @c45552f500559b7c7) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c255f4643803f005e (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16]).get) false (by decide) (by decide) (by exact @c82b8f3366a415b4e) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3ed0f59bfbdcde6b (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17]).get) false (by decide) (by decide) (by exact @cd3c732d24d14bc29) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ c3fe105d0d3fd89c5 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18]).get) false (by decide) (by decide) (by exact @c6a2e8b1abfe8c8c6) (by omega)
  · change 0≤_ at enough
    exact @SingleCatalog.placed _ _ _ _ _ cb7f53e82d9696629 (Sum.elim (Option.elim · 0 ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get) ([13, 14, 15, 16, 17, 18, 19]).get) false (by decide) (by decide) (by exact @c4f86e0bb64a86689) (by omega)

theorem s89tail (r t e : ℕ) (degree : 5≤r+2*t+e) (core : s89coreCost t≤e) :
    Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true r t) (29+2*r+2*t+e) := by
  apply PendantPivot.labelled (D:=(edge c9b9657bd11d4544a)) (p:=9) (edge c4d4e49288a009e13) {0} 3 ⟨s89labels,by decide⟩ rfl (by decide)
  intro V _ R ht size
  apply PendantPivot.at_counts (B:=20) (a:=3+r) (extra:=e) (edge c4d4e49288a009e13) {0} (by exact @cd656f10873c564e8)
    (by omega) (by decide) (fun h => by exact @s89pruned t e h core)
    (fun _ => by rw [Fintype.card_fin, show ({0} : Finset (Fin 12)).card=1 by decide]; omega) R ht
  rw [Fintype.card_fin]; omega

theorem s89proved (r t : ℕ) : Universal (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true r t)
    (29+2*r+2*t+s89cost r t) := by
  intro V _ R ht
  let Q : ℕ → Prop := fun e => 29+2*r+2*t+e≤Fintype.card V →
    Embeds (PendantPivot.Growth (edge c9b9657bd11d4544a) 9 true r t) R
  have pick (q : Prop) [Decidable q] (a b : ℕ) (yes : q → Q a) (no : ¬q → Q b) :
      Q (if q then a else b) := by split <;> rename_i h <;> first | exact yes h | exact no h
  change Q (s89cost r t)
  unfold s89cost
  refine pick (r=0 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r0t0 R ht
  refine pick (r=1 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r1t0 R ht
  refine pick (r=2 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r2t0 R ht
  refine pick (r=3 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r3t0 R ht
  refine pick (r=4 ∧ t=0) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r4t0 R ht
  refine pick (r=0 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r0t1 R ht
  refine pick (r=1 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r1t1 R ht
  refine pick (r=2 ∧ t=1) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r2t1 R ht
  refine pick (r=0 ∧ t=2) _ _ ?_ (fun _ => ?_)
  · rintro ⟨rfl,rfl⟩; exact s89r0t2 R ht
  exact s89tail r t _ (by omega) (by omega) R ht

noncomputable def s89 : SingleCatalog.Site :=
  ⟨"c16-226807538",c9b9657bd11d4544a,9,true,s89cost,0,s89cap,fun r t => by exact @s89proved r t⟩

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases

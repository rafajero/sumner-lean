import Sumner_EqualScore
import Sumner_SingleLayer00x00
import Sumner_SingleLayer00x01
import Sumner_SingleLayer00x02
import Sumner_SingleLayer00x03
import Sumner_SingleLayer00x07
import Sumner_SingleLayer00x08
import Sumner_SingleLayer00x12
import Sumner_SingleLayer00x13
import Sumner_SingleLayer01x00
import Sumner_SingleLayer02x02
import Sumner_SingleLayer02x05
import Sumner_SingleLayer02x06
import Sumner_SingleLayer02x09
import Sumner_SingleLayer03x01
import Sumner_SingleLayer03x04
import Sumner_SingleLayer04x02
import Sumner_SingleLayer04x04
import Sumner_SingleLayer04x07
import Sumner_SingleLayer05x00
import Sumner_SingleLayer06x00
import Sumner_SingleLayer06x02
import Sumner_SingleLayer06x03
import Sumner_SingleLayer07x00

namespace SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem cfada12590cdbe0de : Universal (edge cd62e6cfcda2dc196) 18 :=
  combine_pieces cd62e6cfcda2dc196 cdb988f8beddd5e25 cf6e31052a120d75e ([.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 7, .inl 8, .inr 0, .inr 1, .inl 9, .inl 10]).get
    18 2 (by exact @c11a0fc987dbad11d) (by exact @c7a9b827b73cf5980) (by decide) (by decide)

def cb9265676bb95729b : Rule (edge cb98c164bdf59d50c) :=
  labelled_rule cb98c164bdf59d50c c506505ea77394bb5 cd62e6cfcda2dc196 ([.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11), .inr (.inl 12)]).get
    0 18 (by exact @c7227043c9b76d235) (by exact @cfada12590cdbe0de) (by decide) (by decide)

theorem c8c885729ea285d10 : Universal (edge cb98c164bdf59d50c) 21 :=
  by_window ([cc2a054ffe2605b6f, cb9265676bb95729b, c4f7dcdf4190e3572] : List (Rule (edge cb98c164bdf59d50c))).get 21 0 10 (by decide) (by decide)

theorem c87f44193ca8fab8b : Universal (edge ce2a9b67fe38c8d31) 17 :=
  by_window ([c0bf8ffef70bb1a15, c7e407efe15db6bf3] : List (Rule (edge ce2a9b67fe38c8d31))).get 17 8 0 (by decide) (by decide)

theorem c0c1613b7cf1de6b9 : Universal (edge c51f0c95b5546d059) 14 :=
  by_window ([c3f2b26771096d961, cb4afed37df5a9ef2, c76c8d55510fd7f37] : List (Rule (edge c51f0c95b5546d059))).get 14 0 7 (by decide) (by decide)

def c6e1db275f0dfb3b4 : Rule (edge cc8e2c5242b53af5a) :=
  labelled_rule cc8e2c5242b53af5a c506505ea77394bb5 c51f0c95b5546d059 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c0c1613b7cf1de6b9) (by decide) (by decide)

theorem c0f54ac4e53e27dfe : Universal (edge cc8e2c5242b53af5a) 17 :=
  ScoreSeed.by_scores ([ce9f5714c80b7c2e1, c9c589f6928b2cb54, c12acb10189697022, c6e1db275f0dfb3b4] : List (Rule (edge cc8e2c5242b53af5a))).get 17 7 8 (by decide) cbc394cfef9dee079

def c085833db3a1be1f8 : Rule (edge c73e37a76cc883430) :=
  labelled_rule c73e37a76cc883430 c506505ea77394bb5 cc8e2c5242b53af5a ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10)]).get
    0 17 (by exact @c7227043c9b76d235) (by exact @c0f54ac4e53e27dfe) (by decide) (by decide)

theorem c144ef7b7ac46cd01 : Universal (edge c73e37a76cc883430) 19 :=
  ScoreSeed.by_scores ([cd8c3f258ff1a6d75, c3671b39d7a890131, c7b2baced793c5bd2, c085833db3a1be1f8] : List (Rule (edge c73e37a76cc883430))).get 19 8 9 (by decide) c4d2dd43c859d446e

def c9ae7c6c8d86a0ffb : Rule (edge c0b26b12677e77dd0) :=
  labelled_rule c0b26b12677e77dd0 c506505ea77394bb5 cb10dd8336e621517 ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9), .inr (.inl 10), .inr (.inl 11)]).get
    0 16 (by exact @c7227043c9b76d235) (by exact @cdcc99732b705a0e0) (by decide) (by decide)

theorem ce2955aa520e732b5 : Universal (edge c0b26b12677e77dd0) 22 :=
  ScoreSeed.by_scores ([c34ce57421c8bfaaa, c4eddf76524984745, c9ae7c6c8d86a0ffb] : List (Rule (edge c0b26b12677e77dd0))).get 22 10 11 (by decide) (PortOrder.turn_middle (D:=edge c0b26b12677e77dd0) (E:=edge c07ee2027f88bdb5e) (by decide) ce78340f76cd00300 (by decide))

def c1224726c66dbc784 : Rule (edge c4428b0f6eb45d3e1) :=
  labelled_rule c4428b0f6eb45d3e1 c506505ea77394bb5 cdd7ee805be353c3b ([.inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr ()), .inr (.inl 3), .inr (.inl 4), .inr (.inl 5), .inr (.inl 6), .inr (.inl 7), .inr (.inl 8), .inr (.inl 9)]).get
    0 14 (by exact @c7227043c9b76d235) (by exact @c42cca0adca6db7d2) (by decide) (by decide)

theorem c5ce721606338da1f : Universal (edge c4428b0f6eb45d3e1) 16 :=
  by_window ([c6a379c850457430d, c1224726c66dbc784, c2d613149ebbc9ed4] : List (Rule (edge c4428b0f6eb45d3e1))).get 16 0 7 (by decide) (by decide)

theorem c8dcb967d736ec01c : Universal (edge c91d412125e110297) 18 :=
  LeafCertificates.relabel c91d412125e110297 c5b6959940f20ea2a ([1, 0, 8, 9, 10, 11, 2, 4, 5, 6, 3, 7]).get false (by decide) (by decide) (by exact @c4b8bf982d73145d3) (by decide)

theorem c7dba6217607bb3f7 : Universal (edge ca7164b7eb6d84c41) 18 :=
  ScoreSeed.by_scores ([c04b00f627fec13cf, c060b61d0166de6af, cbcd382f4d812782f] : List (Rule (edge ca7164b7eb6d84c41))).get 18 5 9 (by decide) c7aff3a017a32241c

theorem c3dc91a2b3057325e : Universal (edge c634242b3904eae3c) 18 :=
  LeafCertificates.relabel c634242b3904eae3c c1f452eea28d06712 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]).get false (by decide) (by decide) (by exact @c7b8bb114ff116f15) (by decide)

theorem c87ebdfad9f18e15c : Universal (edge c35fc58f858625656) 20 :=
  LeafCertificates.relabel c35fc58f858625656 c9807b9b66ba22740 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @c16240bf351cf2f27) (by decide)

theorem c324dcfa0114f2df1 : Universal (edge cc9998e00889b84bd) 16 :=
  LeafCertificates.relabel cc9998e00889b84bd c00b1a30da68c93f8 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9]).get false (by decide) (by decide) (by exact @ceee6868957c884e6) (by decide)

theorem c3beb86735f4c31b1 : Universal (edge c26f56f51a2781e48) 17 :=
  LeafCertificates.relabel c26f56f51a2781e48 ce2a9b67fe38c8d31 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]).get true (by decide) (by decide) (by exact @c87f44193ca8fab8b) (by decide)

theorem cc2432c5b332a6e53 : Universal (edge c7c46064d974799f3) 20 :=
  LeafCertificates.relabel c7c46064d974799f3 c5a82fd754ddec8d5 ([1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]).get false (by decide) (by decide) (by exact @c4c0ece1d2821e4fa) (by decide)

end SumnerLocal.ThreeArmBounds.Pivot.SingleBranchCases
